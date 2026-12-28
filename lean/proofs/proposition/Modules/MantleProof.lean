import Target

def genericPlacement {n d : ℕ} (p : Fin n → Fin d → ℝ) :=
  AlgebraicIndependent ℚ (fun z : Fin n × Fin d => p z.1 z.2)

def minimalRigid {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.edgeSet.ncard = d*n - Nat.choose (d+1) 2 ∧
  ∀ p : Fin n → Fin d → ℝ, genericPlacement p → rankRigid G p

def fills {V : Type} (r : ℕ) (G H : SimpleGraph V) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
    ∃ S : Finset V, S.card = r ∧ x ∈ S ∧ y ∈ S ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v

def minimalSat {V : Type} [Fintype V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  Relation.ReflTransGen (fills r) G ⊤ ∧
    G.edgeSet.ncard = (r-2)*Fintype.card V - Nat.choose (r-1) 2

def rigidAt {m : ℕ} (d : ℕ) (H : SimpleGraph (Fin m)) :=
  ∀ p : Fin m → Fin d → ℝ, genericPlacement p → rankRigid H p

namespace Allocation
open Cardinal
open scoped Cardinal

theorem generic_exists (n d : ℕ) :
    ∃ p : Fin n → Fin d → ℝ, genericPlacement p := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  let x : s → ℝ := Subtype.val
  have hx : IsTranscendenceBasis ℚ x := hs
  have : Infinite s := by
    by_contra! h
    let : Finite s := h
    let := hx.isAlgebraic
    have he := Cardinal.mk_congr hx.1.aevalEquiv.toEquiv
    have hle := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range x)) ℝ
    rw [← he] at hle
    have hsmall : Cardinal.mk (MvPolynomial s ℚ) ≤ ℵ₀ :=
      MvPolynomial.cardinalMk_le_max.trans
        (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
    exact (aleph0_lt_mk_iff.mpr (inferInstance : Uncountable ℝ)).not_ge
      (hle.trans (max_le hsmall le_rfl))
  let e := Infinite.natEmbedding s
  let f : Fin n × Fin d ↪ s := (Encodable.encode' (α := Fin n × Fin d)).trans e
  exact ⟨fun i j => x (f (i,j)),hx.1.comp f f.injective⟩

end Allocation

namespace Allocation
open MvPolynomial
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

theorem star_independent (hp : genericPlacement p)
    (x : Fin n) (y : Fin d → Fin n) (hy : Function.Injective y)
    (hx : ∀ i, y i ≠ x) :
    LinearIndependent ℝ (fun i => p (y i) - p x) := by
  classical
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin d) ℚ) :=
    fun i j => X (y i,j) - X (x,j)
  let f := aeval (R := ℚ) (fun z : Fin n × Fin d => p z.1 z.2)
  let g := aeval (R := ℚ) (fun z : Fin n × Fin d => if z.1 = y z.2 then (1:ℚ) else 0)
  have hM : g.mapMatrix M = 1 := by
    ext i j
    change g (X (y i,j) - X (x,j)) = _
    simp [g, hy.eq_iff, (hx j).symm, Matrix.one_apply]
  have hne : M.det ≠ 0 := by
    intro h
    have he := g.map_det M
    rw [h, map_zero, hM, Matrix.det_one] at he
    exact zero_ne_one he
  have he : f.mapMatrix M = (fun i => p (y i) - p x : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    change f (X (y i,j) - X (x,j)) = _
    simp [f]
  have hdet : (f.mapMatrix M).det ≠ 0 := by
    rw [← f.map_det]
    intro h
    exact hne (hp (show f M.det = f 0 by rw [map_zero,h]))
  rw [he] at hdet
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

lemma independent_on (hp : genericPlacement p) (x : Fin n) (T : Finset (Fin n))
    (hc : T.card = d) (hx : x ∉ T) :
    LinearIndepOn ℝ (fun i => p i - p x) ↑T := by
  classical
  let e := T.equivFinOfCardEq hc
  have hi := star_independent hp x (fun i => (e.symm i).val)
    (fun _ _ h => e.symm.injective (Subtype.ext h))
    (fun i h => hx (h ▸ (e.symm i).property))
  change LinearIndependent ℝ (fun i : T => p i - p x)
  simpa [Function.comp_def] using hi.comp e e.injective

theorem stress (hp : genericPlacement p) (W : Finset (Fin n)) (hw : W.card = d+2) :
    ∃ c : Fin n → ℝ, (∀ i ∈ W, c i ≠ 0) ∧
      ∑ i ∈ W, c i = 0 ∧ ∑ i ∈ W, c i • p i = 0 := by
  classical
  let a := fun i => (p i, (1:ℝ))
  have hdep : ¬ LinearIndepOn ℝ a ↑W := by
    intro hi
    have h := LinearIndependent.fintype_card_le_finrank hi
    simp [Module.finrank_prod,hw] at h
  obtain ⟨c,hc,j,hj,hne⟩ := not_linearIndepOn_finset_iff.mp hdep
  have h0 : ∑ i ∈ W, c i = 0 := by
    simpa [a,Prod.snd_sum] using congrArg Prod.snd hc
  have h1 : ∑ i ∈ W, c i • p i = 0 := by
    simpa [a,Prod.fst_sum] using congrArg Prod.fst hc
  refine ⟨c,?_,h0,h1⟩
  intro i hi hz
  have hij : j ≠ i := by rintro rfl; contradiction
  let S := W.erase i
  have hjS : j ∈ S := mem_erase.mpr ⟨hij,hj⟩
  have hs : S.card = d+1 := by simp [S,card_erase_of_mem hi,hw]
  have hsum : ∑ k ∈ S, c k = 0 := by
    rw [← add_sum_erase W c hi,hz,zero_add] at h0
    exact h0
  have he : ∑ k ∈ S, c k • (p k - p j) = 0 := by
    rw [← add_sum_erase W (fun k => c k • p k) hi,hz,zero_smul,zero_add] at h1
    change ∑ k ∈ S, c k • p k = 0 at h1
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hsum,h1,zero_smul,sub_zero]
  rw [← add_sum_erase S _ hjS,sub_self,smul_zero,zero_add] at he
  have hk := independent_on hp j (S.erase j)
    (by rw [card_erase_of_mem hjS,hs]; omega) (notMem_erase _ _)
  have hzero := linearIndepOn_finset_iff.mp hk c he
  rw [← add_sum_erase S c hjS,sum_eq_zero hzero,add_zero] at hsum
  exact hne hsum
end Allocation

namespace Allocation
open Finset
abbrev Vec (n d : ℕ) := Fin n × Fin d → ℝ
variable {n d : ℕ} (p : Fin n → Fin d → ℝ)

def half (i j : Fin n) : Vec n d :=
  fun z => if z.1 = i then p i z.2 - p j z.2 else 0

def bar (i j : Fin n) : Vec n d := half p i j + half p j i

theorem bar_comm (i j : Fin n) : bar p i j = bar p j i := add_comm _ _

@[simp] theorem bar_diag (i : Fin n) : bar p i i = 0 := by
  ext z
  simp [bar,half]

theorem bar_eq_row (G : SimpleGraph (Fin n))
    (e : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}) :
    bar p e.val.1 e.val.2 = rigidityMatrix G p e := by
  ext z
  have h := e.property.1.ne
  simp only [bar,half,Pi.add_apply,rigidityMatrix]
  split_ifs with h1 h2 <;> grind

lemma stress_cancel (W : Finset (Fin n)) (c : Fin n → ℝ)
    (h0 : ∑ i ∈ W, c i = 0) (h1 : ∑ i ∈ W, c i • p i = 0) :
    ∑ e ∈ W ×ˢ W, (c e.1 * c e.2) • bar p e.1 e.2 = 0 := by
  have lone (i : Fin n) : ∑ j ∈ W, (c i * c j) • half p i j = 0 := by
    funext z
    by_cases h : z.1 = i
    · have h2 := congrFun h1 z.2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, half, h, ↓reduceIte, smul_eq_mul, Pi.zero_apply,
        mul_assoc]
      rw [← mul_sum]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, h0, h2, zero_mul, sub_zero, mul_zero]
    · simp [Finset.sum_apply,half,h]
  rw [sum_product]
  simp only [bar,smul_add,sum_add_distrib,lone,zero_add]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by simpa only [mul_comm] using lone i

lemma pair_in (W : Finset (Fin n)) (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W)
    (hne : x ≠ y) (L : Submodule ℝ (Vec n d))
    (f : Fin n → Fin n → Vec n d) (hs : f y x = f x y)
    (hz : ∑ e ∈ W ×ˢ W, f e.1 e.2 = 0)
    (ho : ∀ i ∈ W, ∀ j ∈ W, ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → f i j ∈ L) :
    f x y ∈ L := by
  let A := W ×ˢ W
  have ha : (x,y) ∈ A := mem_product.mpr ⟨hx,hy⟩
  have hb : (y,x) ∈ A.erase (x,y) :=
    mem_erase.mpr ⟨by simp [hne.symm], mem_product.mpr ⟨hy,hx⟩⟩
  let g := fun e : Fin n × Fin n => f e.1 e.2
  have hrest : ∑ e ∈ (A.erase (x,y)).erase (y,x), g e ∈ L := by
    apply L.sum_mem
    rintro ⟨i,j⟩ h
    simp only [A,mem_erase,mem_product,ne_eq,Prod.mk.injEq] at h
    exact ho i h.2.2.1 j h.2.2.2 h.2.1 h.1
  change ∑ e ∈ A, g e = 0 at hz
  rw [← add_sum_erase A g ha,← add_sum_erase _ g hb,← add_assoc] at hz
  have he : f x y + f y x ∈ L := by
    rw [show f x y + f y x = _ from eq_neg_of_add_eq_zero_left hz]
    exact L.neg_mem hrest
  rw [hs,← two_smul ℝ] at he
  exact (L.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp he

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

lemma clique_in (hp : genericPlacement p) (W : Finset (Fin n)) (hw : W.card = d+2)
    (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y)
    (L : Submodule ℝ (Vec n d))
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → bar p i j ∈ L) :
    bar p x y ∈ L := by
  obtain ⟨c,hc,h0,h1⟩ := stress hp W hw
  apply (L.smul_mem_iff (mul_ne_zero (hc x hx) (hc y hy))).mp
  refine pair_in W x y hx hy hne L (fun i j => (c i * c j) • bar p i j)
    ?_ (stress_cancel p W c h0 h1) ?_
  · rw [mul_comm,bar_comm]
  · intro i hi j hj a b
    apply L.smul_mem
    by_cases hij : i = j
    · subst j
      simp
    exact h i hi j hj hij a b

def supported (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n))
    (L : Submodule ℝ (Vec n d)) : Prop := ∀ i j, G.Adj i j → bar p i j ∈ L

theorem supported.fill {G H : SimpleGraph (Fin n)} {L : Submodule ℝ (Vec n d)}
    (hG : supported p G L) (hp : genericPlacement p) (e : fills (d+2) G H) :
    supported p H L := by
  obtain ⟨x,y,hne,_,he,W,hw,hx,hy,hW⟩ := e
  have hxy : bar p x y ∈ L := by
    apply clique_in hp W hw x y hx hy hne
    intro i hi j hj hij h1 h2
    exact hG i j (((he i j).mp (hW i hi j hj hij)).resolve_right (not_or.mpr ⟨h1,h2⟩))
  intro i j hij
  rcases (he i j).mp hij with hij|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hG i j hij
  · exact hxy
  · rw [bar_comm]
    exact hxy

noncomputable def rows (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n)) :=
  Submodule.span ℝ (Set.range (rigidityMatrix G p))

theorem rows_support (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    supported p G (rows p G) := by
  have h (i j : Fin n) (lt : i < j) (a : G.Adj i j) : bar p i j ∈ rows p G :=
    Submodule.subset_span ⟨⟨(i,j),lt,a⟩,(bar_eq_row p G ⟨(i,j),lt,a⟩).symm⟩
  intro i j a
  rcases a.ne.lt_or_gt with lt | gt
  · exact h i j lt a
  · rw [bar_comm]
    exact h j i gt a.symm

theorem full_support {G : SimpleGraph (Fin n)} (hp : genericPlacement p)
    (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    supported p ⊤ (rows p G) := by
  generalize (⊤ : SimpleGraph (Fin n)) = H at path ⊢
  induction path with
  | refl => exact rows_support G p
  | tail _ e ih => exact ih.fill hp e

theorem rank_rows (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank = Module.finrank ℝ (rows p G) :=
  Matrix.rank_eq_finrank_span_row _

end Allocation

namespace Allocation
open Finset Module
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

def atVertex (L : Submodule ℝ (Vec n d)) (x : Fin n) : L →ₗ[ℝ] (Fin d → ℝ) where
  toFun v j := -v.val (x,j)
  map_add' := by intros; ext; simp [add_comm]
  map_smul' := by intros; ext; simp

lemma projected_rank (hp : genericPlacement p) (hn : d < n)
    (L : Submodule ℝ (Vec n d)) (x : Fin n) (S : Finset (Fin n)) (hx : x ∉ S)
    (h : ∀ i ∈ S, bar p x i ∈ L) :
    min d S.card ≤ finrank ℝ (LinearMap.range (atVertex L x)) := by
  classical
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (min_le_right d S.card)
  have hs : T ⊆ univ.erase x := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; exact hx (hT hi),mem_univ _⟩
  obtain ⟨U,htu,hu,huc⟩ := exists_subsuperset_card_eq hs
    (hc.le.trans (min_le_left _ _)) (by simp; omega : d ≤ (univ.erase x).card)
  have hind := independent_on hp x U huc (fun e => notMem_erase x _ (hu e))
  have hli : LinearIndependent ℝ (fun i : T => p i - p x) :=
    hind.mono (show (T : Set (Fin n)) ⊆ U from fun _ hi => htu hi)
  have hle : Submodule.span ℝ (Set.range (fun i : T => p i - p x)) ≤
      LinearMap.range (atVertex L x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : x ≠ i.val := (mem_erase.mp (hs i.property)).1.symm
    refine ⟨⟨_, h i (hT i.property)⟩,?_⟩
    ext j
    simp [atVertex, bar, half, he]
  have b := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli,Fintype.card_coe,hc] at b

theorem rank_lower_aux (hp : genericPlacement p) (hn : d < n)
    (S : Finset (Fin n)) (L : Submodule ℝ (Vec n d))
    (h : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ L) :
    d * S.card + (d+1-S.card).choose 2 ≤ finrank ℝ L + (d+1).choose 2 := by
  classical
  induction S using Finset.induction_on generalizing L with
  | empty => simp
  | @insert x S hx ih =>
    let f := atVertex L x
    have hr := projected_rank hp hn L x S hx
      (fun i hi => h x (mem_insert_self _ _) i (mem_insert_of_mem hi))
    let K := (LinearMap.ker f).map L.subtype
    have hk : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ K := by
      intro i hi j hj
      have hxi : x ≠ i := by rintro rfl; contradiction
      have hxj : x ≠ j := by rintro rfl; contradiction
      refine ⟨⟨_, h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      ext k
      simp [f,atVertex,bar,half,hxi,hxj]
    have hb := ih K hk
    unfold K at hb
    rw [Submodule.finrank_map_subtype_eq] at hb
    have ht := f.finrank_range_add_finrank_ker
    change min d S.card ≤ finrank ℝ (LinearMap.range f) at hr
    rw [card_insert_of_notMem hx,Nat.mul_succ]
    have he : (d+1-S.card).choose 2 = (d+1-(S.card+1)).choose 2 + (d-S.card) := by
      by_cases hsd : S.card ≤ d
      · rw [show d+1-S.card = (d-S.card)+1 by omega,
            show d+1-(S.card+1) = d-S.card by omega,Nat.choose_succ_succ,Nat.choose_one_right]
        exact Nat.add_comm _ _
      · rw [show d+1-S.card = 0 by omega,show d+1-(S.card+1) = 0 by omega,
            show d-S.card = 0 by omega]; simp
    omega
end Allocation

namespace Allocation
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}
open SimpleGraph
abbrev Edge (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

def orient (G : SimpleGraph (Fin n)) (e : Edge G) : G.edgeSet :=
  ⟨s(e.val.1,e.val.2),e.property.2⟩

lemma orient_bij (G : SimpleGraph (Fin n)) : Function.Bijective (orient G) := by
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩ ⟨⟨u,v⟩,huv,_⟩ he
    change a < b at hab
    change u < v at huv
    have he' : s(a,b) = s(u,v) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim (lt_asymm hab huv)
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change G.Adj a b at he
      rcases he.ne.lt_or_gt with h|h
      · exact ⟨⟨(a,b),h,he⟩,rfl⟩
      exact ⟨⟨(b,a),h,he.symm⟩,Subtype.ext Sym2.eq_swap⟩

lemma rank_le_edges (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank ≤ G.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite (Edge G)
  let := Fintype.ofFinite G.edgeSet
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr (Equiv.ofBijective _ (orient_bij G))]
  exact Matrix.rank_le_card_height _

lemma rank_lower {G : SimpleGraph (Fin n)} (hp : genericPlacement p)
    (hn : d < n) (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    d*n - (d+1).choose 2 ≤ (rigidityMatrix G p).rank := by
  have h := rank_lower_aux hp hn Finset.univ (rows p G) (by
    intro i _ j _
    by_cases h : i = j
    · subst j; simp
    exact full_support hp path i j h)
  rw [Finset.card_univ,Fintype.card_fin,← rank_rows] at h
  omega

lemma bound_of_path {G : SimpleGraph (Fin n)} (hn : d < n)
    (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    d*n - (d+1).choose 2 ≤ G.edgeSet.ncard := by
  obtain ⟨p,hp⟩ := generic_exists n d
  exact (rank_lower hp hn path).trans (rank_le_edges G p)

lemma rigid_of_sat {G : SimpleGraph (Fin n)} (hn : d < n)
    (hs : minimalSat (d+2) G) : rigidAt d G := by
  intro p hp
  have hc : G.edgeSet.ncard = d*n - (d+1).choose 2 := by simpa using hs.2
  exact le_antisymm ((rank_le_edges G p).trans hc.le) (rank_lower hp hn hs.1)

lemma bound_of_rigid {G : SimpleGraph (Fin n)} (hr : rigidAt d G) :
    d*n - (d+1).choose 2 ≤ G.edgeSet.ncard := by
  obtain ⟨p,hp⟩ := generic_exists n d
  exact (hr p hp).ge.trans (rank_le_edges G p)

theorem no_redundancy {G : SimpleGraph (Fin n)} (hr : rigidAt d G)
    (hc : G.edgeSet.ncard = d*n - (d+1).choose 2) {x y : Fin n} (h : G.Adj x y)
    (hp : genericPlacement p) : bar p x y ∉ rows p (G.deleteEdges {s(x,y)}) := by
  intro hxy
  let H := G.deleteEdges {s(x,y)}
  have hs : supported p G (rows p H) := by
    intro i j hij
    by_cases h' : s(i,j) = s(x,y)
    · rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hxy
      · rw [bar_comm]; exact hxy
    exact rows_support H p i j (deleteEdges_adj.mpr ⟨hij,h'⟩)
  have hle : rows p G ≤ rows p H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [← bar_eq_row]
    exact hs _ _ e.property.2
  have hrank := Submodule.finrank_mono hle
  rw [← rank_rows,← rank_rows,show (rigidityMatrix G p).rank = _ from hr p hp,← hc] at hrank
  have hlt : H.edgeSet.ncard < G.edgeSet.ncard := by
    unfold H
    rw [edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_lt_of_mem (show s(x,y) ∈ G.edgeSet from h)
  exact hlt.not_ge (hrank.trans (rank_le_edges H p))
end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ}

structure ClosedOn (d : ℕ) (U : Finset (Fin n)) (R : Fin n → Fin n → Prop) : Prop where
  diag : ∀ i, R i i
  symm : ∀ {i j}, R i j → R j i
  step : ∀ (W : Finset (Fin n)), W ⊆ U → W.card = d+2 →
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → R i j) → R x y

theorem path_le {G H : SimpleGraph (Fin n)}
    (e : Relation.ReflTransGen (fills (d+2)) G H) : G ≤ H := by
  induction e with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨_,_,_,_,adj,_⟩ := e
    exact le_trans ih (fun i j h => (adj i j).mpr (.inl h))

lemma maximal_path (G : SimpleGraph (Fin n)) (d : ℕ) :
    ∃ H, Relation.ReflTransGen (fills (d+2)) G H ∧
      ClosedOn d univ (fun i j => i = j ∨ H.Adj i j) := by
  classical
  let A := univ.filter (Relation.ReflTransGen (fills (d+2)) G)
  have ha : G ∈ A := mem_filter.mpr ⟨mem_univ _,.refl⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image A (fun H => H.edgeSet.ncard) ⟨_,ha⟩
  have hpath := (mem_filter.mp hH).2
  refine ⟨H,hpath,fun _ => .inl rfl,fun e => e.imp Eq.symm Adj.symm,?_⟩
  intro W _ hw x hx y hy hxy h
  by_contra hd
  have hn : ¬ H.Adj x y := fun a => hd (.inr a)
  let K := H ⊔ SimpleGraph.fromRel (fun i j => i = x ∧ j = y)
  have e (i j) : K.Adj i j ↔ H.Adj i j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by
    simp only [K,sup_adj,SimpleGraph.fromRel_adj]
    grind
  have he : fills (d+2) H K := by
    refine ⟨x,y,hxy,hn,e,W,hw,hx,hy,?_⟩
    intro i hi j hj hij
    rw [e]
    by_cases h1 : i=x ∧ j=y
    · exact .inr (.inl h1)
    by_cases h2 : i=y ∧ j=x
    · exact .inr (.inr h2)
    exact .inl ((h i hi j hj hij h1 h2).resolve_left hij)
  have hlt : H < K := by
    refine lt_of_le_not_ge le_sup_left (fun hle => hn (hle ?_))
    exact (e x y).mpr (.inr (.inl ⟨rfl,rfl⟩))
  exact (Set.ncard_lt_ncard (edgeSet_strict_mono hlt)).not_ge
    (hmax K (mem_filter.mpr ⟨mem_univ _,hpath.tail he⟩))

abbrev loc (U : Finset (Fin n)) := U.orderEmbOfFin rfl

lemma loc_mem (U : Finset (Fin n)) (i : Fin U.card) : loc U i ∈ U :=
  orderEmbOfFin_mem U rfl i

lemma exists_loc {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) : ∃ i, loc U i = x := by
  change x ∈ Set.range (U.orderEmbOfFin rfl)
  rwa [range_orderEmbOfFin]

lemma pull_closed {U : Finset (Fin n)} {R : Fin U.card → Fin U.card → Prop}
    (hr : ClosedOn d univ R) (f : Fin n → Fin U.card) (hf : Function.LeftInverse f (loc U)) :
    ClosedOn d U (fun i j => R (f i) (f j)) := by
  have hi : Set.InjOn f ↑U := by
    intro i h j k he
    obtain ⟨a,rfl⟩ := exists_loc (U := U) h
    obtain ⟨b,rfl⟩ := exists_loc (U := U) k
    rw [hf a,hf b] at he
    rw [he]
  refine ⟨fun _ => hr.diag _,fun h => hr.symm h,?_⟩
  intro W hw hc x hx y hy hxy h
  apply hr.step (W.image f) (subset_univ _) (by
    rw [card_image_of_injOn (hi.mono (show (W : Set (Fin n)) ⊆ (U : Set (Fin n)) from fun _ h => hw h)),hc])
    _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) (fun e => hxy (hi (hw hx) (hw hy) e))
  intro i h1 j h2 hij a b
  obtain ⟨i,hi, rfl⟩ := mem_image.mp h1
  obtain ⟨j,hj, rfl⟩ := mem_image.mp h2
  exact h i hi j hj (fun e => hij (congrArg f e))
    (fun e => a (e.imp (congrArg f) (congrArg f)))
    (fun e => b (e.imp (congrArg f) (congrArg f)))

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {R : Fin n → Fin n → Prop}
lemma attach (hr : ClosedOn d U R) {B : Finset (Fin n)} (hb : B ⊆ U)
    (hc : B.card = d) (hcl : ∀ i ∈ B, ∀ j ∈ B, R i j)
    {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U)
    (h1 : ∀ i ∈ B, R x i) (h2 : ∀ i ∈ B, R y i) : R x y := by
  classical
  by_cases h : x = y
  · subst y; exact hr.diag _
  by_cases hxb : x ∈ B
  · exact hr.symm (h2 x hxb)
  by_cases hyb : y ∈ B
  · exact h1 y hyb
  apply hr.step (insert x (insert y B)) (insert_subset hx (insert_subset hy hb))
    (by simp [h,hxb,hyb,hc]) x (mem_insert_self _ _) y (by simp) h
  intro i hi j hj _ a b
  have h3 (k) (hk : k ∈ B) := hr.symm (h1 k hk)
  have h4 (k) (hk : k ∈ B) := hr.symm (h2 k hk)
  simp only [mem_insert] at hi hj
  grind

lemma closed_path {H : SimpleGraph (Fin n)} (hr : ClosedOn d univ R)
    (h : ∀ i j, G.Adj i j → R i j) (p : Relation.ReflTransGen (fills (d+2)) G H) :
    ∀ i j, H.Adj i j → R i j := by
  induction p with
  | refl => exact h
  | tail _ e ih =>
    obtain ⟨x,y,ne,_,adj,W,hw,hx,hy,cl⟩ := e
    have he := hr.step W (subset_univ _) hw x hx y hy ne (by
      intro i hi j hj hij a b
      exact ih i j (((adj i j).mp (cl i hi j hj hij)).resolve_right (not_or.mpr ⟨a,b⟩)))
    intro i j hij
    rcases (adj i j).mp hij with a|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ih i j a
    · exact he
    · exact hr.symm he

end Allocation

namespace Mantle
open Cardinal
open scoped Cardinal

lemma infinite_basis {s : Set ℝ}
    (hx : IsTranscendenceBasis ℚ ((↑) : s → ℝ)) : Infinite s := by
  by_contra! h
  let : Finite s := h
  let := hx.isAlgebraic
  have he := Cardinal.mk_congr hx.1.aevalEquiv.toEquiv
  have hle := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ
  rw [← he] at hle
  have hsmall : Cardinal.mk (MvPolynomial s ℚ) ≤ ℵ₀ :=
    MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  exact (aleph0_lt_mk_iff.mpr (inferInstance : Uncountable ℝ)).not_ge
    (hle.trans (max_le hsmall le_rfl))

theorem extend_points {α β : Type} [Finite α] [Encodable β] (f : α → β)
    (hf : Function.Injective f) (x : α → ℝ) (hx : AlgebraicIndependent ℚ x) :
    ∃ y : β → ℝ, AlgebraicIndependent ℚ y ∧ ∀ i, y (f i) = x i := by
  classical
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn ℚ id (Set.range x) from hx.coe_range)
  have : Infinite s := infinite_basis hb
  let g : α → s := fun i => ⟨x i,hs (Set.mem_range_self _)⟩
  have hg : Function.Injective g := fun _ _ e => hx.injective (congrArg Subtype.val e)
  let t := (Set.range g)ᶜ
  have : Infinite t := (Set.finite_range g).infinite_compl.to_subtype
  let e := (Encodable.encode' β).trans (Infinite.natEmbedding t)
  let j := fun i => (e i).val
  have hj : Function.Injective j := fun _ _ h => e.injective (Subtype.ext h)
  have hd : Disjoint (Set.range g) (Set.range j) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨i,rfl⟩
    exact (e i).property h
  refine ⟨_,hb.1.comp _ (hf.extend_of_disjoint hg hj hd),?_⟩
  intro i
  simp only [Function.comp_apply,hf.extend_apply]
  rfl

theorem extend_placement {n m d : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (x : Fin m → Fin d → ℝ)
    (hx : AlgebraicIndependent ℚ (fun z : Fin m × Fin d => x z.1 z.2)) :
    ∃ p : Fin n → Fin d → ℝ, AlgebraicIndependent ℚ (fun z : Fin n × Fin d => p z.1 z.2) ∧
      p ∘ f = x := by
  obtain ⟨y,hy,he⟩ := extend_points (Prod.map f (id : Fin d → Fin d))
    (hf.prodMap Function.injective_id) _ hx
  exact ⟨fun i j => y (i,j),hy,funext fun i => funext fun j => he (i,j)⟩
end Mantle

namespace Mantle
open Allocation Finset SimpleGraph
variable {n d : ℕ} (G : SimpleGraph (Fin n))

def nbr (S : Finset (Fin n)) (x : Fin n) := G.neighborSet x ∩ (S : Set (Fin n))
def edges (S : Finset (Fin n)) := Sym2.map (loc S) '' (G.comap (loc S)).edgeSet

lemma mem_edges {S : Finset (Fin n)} {x y : Fin n} :
    s(x,y) ∈ edges G S ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  constructor
  · rintro ⟨e,h,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change G.Adj (loc S a) (loc S b) at h
      rw [Sym2.map_mk,Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨loc_mem _ _,loc_mem _ _,h⟩
      exact ⟨loc_mem _ _,loc_mem _ _,h.symm⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨a,rfl⟩ := exists_loc hx
    obtain ⟨b,rfl⟩ := exists_loc hy
    exact ⟨s(a,b),h,rfl⟩

lemma card_edges (S : Finset (Fin n)) :
    (edges G S).ncard = (G.comap (loc S)).edgeSet.ncard :=
  Set.ncard_image_of_injective _ (Sym2.map.injective (loc S).injective)

lemma univ_edges : edges G univ = G.edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp [mem_edges]

lemma count_insert {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) :
    (edges G (insert x S)).ncard = (edges G S).ncard + (nbr G S x).ncard := by
  classical
  let f : Fin n → Sym2 (Fin n) := fun y => s(x,y)
  have hf : Function.Injective f := by
    intro i j h
    rcases Sym2.eq_iff.mp h with a|a
    · exact a.2
    exact a.2.trans a.1
  have hd : Disjoint (edges G S) (f '' nbr G S x) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨i,_,rfl⟩
    exact hx ((mem_edges G).mp h).1
  have he : edges G (insert x S) = edges G S ∪ f '' nbr G S x := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edges,Set.mem_union,mem_edges]
      constructor
      · rintro ⟨hi,hj,h⟩
        rcases mem_insert.mp hi with rfl|hiS
        · exact .inr ⟨j,⟨h,(mem_insert.mp hj).resolve_left h.ne.symm⟩,rfl⟩
        rcases mem_insert.mp hj with rfl|hj
        · exact .inr ⟨i,⟨h.symm,hiS⟩,Sym2.eq_swap⟩
        exact .inl ⟨hiS,hj,h⟩
      rintro (⟨hi,hj,h⟩|⟨z,⟨hz,h⟩,e⟩)
      · exact ⟨mem_insert_of_mem hi,mem_insert_of_mem hj,h⟩
      change G.Adj x z at hz
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨mem_insert_self _ _,mem_insert_of_mem h,hz⟩
      exact ⟨mem_insert_of_mem h,mem_insert_self _ _,hz.symm⟩
  rw [he,Set.ncard_union_eq hd,Set.ncard_image_of_injective _ hf]

def Tight (d : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  (edges G S).ncard = d*S.card - (d+1).choose 2

lemma clique_size (d : ℕ) : (d+1).choose 2 + (d+1).choose 2 = d*(d+1) := by
  have hc := Nat.choose_two_right (d+1)
  rw [Nat.add_sub_cancel,mul_comm] at hc
  have ev : 2 ∣ d*(d+1) := by
    obtain ⟨k,h⟩ : ∃ k, d=2*k ∨ d+1=2*k := ⟨(d+1)/2,by omega⟩
    rcases h with h|h
    · exact dvd_mul_of_dvd_left ⟨_,h⟩ _
    exact dvd_mul_of_dvd_right ⟨_,h⟩ _
  omega

lemma tight_insert {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) (hs : d < S.card)
    (h : (nbr G S x).ncard = d) : Tight d G (insert x S) ↔ Tight d G S := by
  unfold Tight
  rw [count_insert G hx,card_insert_of_notMem hx,Nat.mul_succ,h]
  have hh : d*(d+1) ≤ d*S.card := Nat.mul_le_mul_left d hs
  have := clique_size d
  omega

lemma tight_small {S : Finset (Fin n)} (hs : S.card = d+1) :
    Tight d G S ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j := by
  have ht : (edges ⊤ S).ncard = (d+1).choose 2 := by
    classical
    have a : (⊤ : SimpleGraph (Fin n)).comap (loc S) = ⊤ := by
      ext i j; exact not_congr (loc S).injective.eq_iff
    rw [card_edges,a,← Set.fintypeCard_eq_ncard,card_edgeSet,card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin,hs]
  have sub : edges G S ⊆ edges ⊤ S := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edges,mem_edges]
      exact fun h => ⟨h.1,h.2.1,h.2.2.ne⟩
  have b := clique_size d
  unfold Tight
  rw [hs]
  constructor
  · intro h i hi j hj ne
    have e := Set.eq_of_subset_of_ncard_le sub (by omega)
    exact ((mem_edges G).mp (e.symm ▸ (mem_edges ⊤).mpr ⟨hi,hj,ne⟩)).2.2
  intro h
  have e : edges ⊤ S ⊆ edges G S := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edges,mem_edges]
      exact fun g => ⟨g.1,g.2.1,h i g.1 j g.2.1 g.2.2⟩
  rw [Set.Subset.antisymm sub e,ht]
  omega
end Mantle

namespace Mantle
open Allocation Finset Module
variable {n m d : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
variable {p : Fin n → Fin d → ℝ}

def Bars (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  Submodule.span ℝ {v | ∃ i ∈ S, ∃ j ∈ S, G.Adj i j ∧ v = bar p i j}

lemma has_bar {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (a : G.Adj i j) :
    bar p i j ∈ Bars p G S := Submodule.subset_span ⟨i,hi,j,hj,a,rfl⟩

lemma bars_le {L : Submodule ℝ (Vec n d)}
    (h : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → bar p i j ∈ L) : Bars p G S ≤ L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,a,rfl⟩
  exact h i hi j hj a

lemma all_rank : finrank ℝ (Bars p G univ) = (rigidityMatrix G p).rank := by
  rw [rank_rows]
  have he : Bars p G univ = rows p G := by
    refine le_antisymm (bars_le (fun i _ j _ => rows_support G p i j)) ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [← bar_eq_row]
    exact has_bar (mem_univ _) (mem_univ _) e.property.2
  rw [he]

def restrictV (S : Finset (Fin n)) : Vec n d →ₗ[ℝ] Vec S.card d where
  toFun v z := v (loc S z.1,z.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma restrict_bar (a b : Fin S.card) : restrictV S (bar p (loc S a) (loc S b)) =
    bar (p ∘ loc S) a b := by
  ext z
  simp [restrictV,bar,half,(loc S).injective.eq_iff]

def padV (f : Fin n → Fin S.card) : Vec S.card d →ₗ[ℝ] Vec n d where
  toFun v z := if z.1 ∈ S then v (f z.1,z.2) else 0
  map_add' := by intros; ext z; by_cases h : z.1 ∈ S <;> simp [h]
  map_smul' := by intros; ext z; by_cases h : z.1 ∈ S <;> simp [h]

lemma pad_bar {f : Fin n → Fin S.card} (hf : Function.LeftInverse f (loc S))
    (a b : Fin S.card) :
    padV (S := S) f (bar (p ∘ loc S) a b) = bar p (loc S a) (loc S b) := by
  ext ⟨i,j⟩
  by_cases h : i ∈ S
  · obtain ⟨c,rfl⟩ := exists_loc h
    simp [padV,h,hf c,bar,half,(loc S).injective.eq_iff]
  have hn (k : Fin S.card) : i ≠ loc S k := fun e => h (e.symm ▸ loc_mem S k)
  simp [padV,h,bar,half,hn]

theorem local_rank (hs : S.Nonempty) :
    finrank ℝ (Bars p G S) = (rigidityMatrix (G.comap (loc S)) (p ∘ loc S)).rank := by
  classical
  have : Nonempty (Fin S.card) := ⟨⟨0,card_pos.mpr hs⟩⟩
  let f := Function.invFun (loc S)
  have hf : Function.LeftInverse f (loc S) := Function.leftInverse_invFun (loc S).injective
  let L := Bars (p ∘ loc S) (G.comap (loc S)) univ
  rw [← all_rank]
  apply le_antisymm
  · have h : Bars p G S ≤ L.map (padV (S := S) f) := by
      apply bars_le
      intro i hi j hj a
      obtain ⟨u,rfl⟩ := exists_loc hi
      obtain ⟨v,rfl⟩ := exists_loc hj
      exact ⟨_,has_bar (mem_univ _) (mem_univ _)
        (show (G.comap (loc S)).Adj u v from a),pad_bar hf u v⟩
    exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
  have h : L ≤ (Bars p G S).map (restrictV S) := by
    apply bars_le
    intro u _ v _ a
    exact ⟨_,has_bar (loc_mem S u) (loc_mem S v) (show G.Adj _ _ from a),restrict_bar u v⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
end Mantle

namespace Mantle
open Allocation Module Finset
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n}
    {p : Fin n → Fin d → ℝ}

lemma rank_bound (hs : S.Nonempty) :
    finrank ℝ (Bars p G S) ≤ (edges G S).ncard := by
  rw [local_rank hs,card_edges]
  exact rank_le_edges _ _

lemma zero_at (hx : x ∉ S) {v : Vec n d} (hv : v ∈ Bars p G S) :
    ∀ j, v (x,j) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,j,hj,_,rfl⟩ := hv
    have hxi : x ≠ i := fun e => hx (e.symm ▸ hi)
    have hxj : x ≠ j := fun e => hx (e.symm ▸ hj)
    simp [bar,half,hxi,hxj]
  | zero => simp
  | add _ _ _ _ a b => intro j; simp [a j,b j]
  | smul _ _ _ h => intro j; simp [h j]

lemma gain_lower (hp : genericPlacement p) (hn : d < n) (hx : x ∉ S) :
    finrank ℝ (Bars p G S) + min d (nbr G S x).ncard ≤
      finrank ℝ (Bars p G (insert x S)) := by
  classical
  let L := Bars p G (insert x S)
  let B := (nbr G S x).toFinset
  have he (i) : i ∈ B ↔ G.Adj x i ∧ i ∈ S := Set.mem_toFinset
  have hr := projected_rank hp hn L x B (fun h => hx ((he _).mp h).2)
    (fun i hi => has_bar (mem_insert_self _ _) (mem_insert_of_mem ((he i).mp hi).2)
      ((he i).mp hi).1)
  rw [show B.card = (nbr G S x).ncard from (Set.ncard_eq_toFinset_card' (nbr G S x)).symm] at hr
  let f := atVertex L x
  have sub : Bars p G S ≤ L :=
    bars_le fun i hi j hj a => has_bar (mem_insert_of_mem hi) (mem_insert_of_mem hj) a
  have hs : Bars p G S ≤ (LinearMap.ker f).map L.subtype := by
    intro v hv
    refine ⟨⟨v,sub hv⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext j
    simp [f,atVertex,zero_at hx hv j]
  have hb := Submodule.finrank_mono hs
  rw [Submodule.finrank_map_subtype_eq] at hb
  rw [add_comm]
  exact (Nat.add_le_add hr hb).trans f.finrank_range_add_finrank_ker.le

lemma gain_aux (B : Set (Fin n)) (h : ∀ i ∈ S, G.Adj x i → bar p x i ∈
    Bars p G S ⊔ Submodule.span ℝ (bar p x '' B)) :
    finrank ℝ (Bars p G (insert x S)) ≤ finrank ℝ (Bars p G S) + B.ncard := by
  classical
  let L := Bars p G S
  let K := Submodule.span ℝ (bar p x '' B)
  have he : Bars p G (insert x S) ≤ L ⊔ K := by
    apply bars_le
    intro i hi j hj a
    rcases mem_insert.mp hi with e|hi'
    · subst i
      exact h _ ((mem_insert.mp hj).resolve_left a.ne.symm) a
    rcases mem_insert.mp hj with e|hj'
    · subst j; rw [bar_comm]; exact h _ hi' a.symm
    exact (show L ≤ L ⊔ K from le_sup_left) (has_bar hi' hj' a)
  have hk : finrank ℝ K ≤ B.ncard :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans Set.ncard_image_le
  have hs := Submodule.finrank_sup_add_finrank_inf_eq L K
  exact (Submodule.finrank_mono he).trans
    ((Nat.le.intro hs).trans (Nat.add_le_add_left hk _))

lemma gain_upper :
    finrank ℝ (Bars p G (insert x S)) ≤ finrank ℝ (Bars p G S) + (nbr G S x).ncard := by
  apply gain_aux
  intro i hi a
  exact (show Submodule.span ℝ (bar p x '' nbr G S x) ≤ _ from le_sup_right)
    (Submodule.subset_span ⟨i,⟨a,hi⟩,rfl⟩)
end Mantle

namespace Mantle
open Allocation Module Finset
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n}
    {p : Fin n → Fin d → ℝ}

lemma top_gain (hp : genericPlacement p) (hx : x ∉ S) (hs : d < S.card) :
    finrank ℝ (Bars p ⊤ (insert x S)) ≤ finrank ℝ (Bars p ⊤ S) + d := by
  classical
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hs.le
  have hct : (T : Set (Fin n)).ncard = d := by simp [hc]
  let L := Bars p ⊤ S ⊔ Submodule.span ℝ (bar p x '' (T : Set (Fin n)))
  conv_rhs => rhs; rw [← hct]
  apply gain_aux
  intro y hy ne
  have hb (i : Fin n) (hi : i ∈ T) : bar p x i ∈ L :=
    (show Submodule.span ℝ (bar p x '' (T : Set (Fin n))) ≤ L from le_sup_right)
      (Submodule.subset_span ⟨i,hi,rfl⟩)
  by_cases h : y ∈ T
  · exact hb y h
  have hx' : x ∉ T := fun w => hx (ht w)
  have hxy : x ≠ y := ne
  apply clique_in hp (insert x (insert y T)) (by simp [hxy,hx',h,hc])
    x y (mem_insert_self _ _) (by simp) hxy L
  intro i hi j hj hij h1 h2
  rcases mem_insert.mp hi with rfl|a
  · apply hb
    exact (mem_insert.mp ((mem_insert.mp hj).resolve_left hij.symm)).resolve_left
      (fun e => h1 ⟨rfl,e⟩)
  rcases mem_insert.mp hj with rfl|b
  · rw [bar_comm]
    exact hb _ ((mem_insert.mp a).resolve_left (fun e => h2 ⟨e,rfl⟩))
  have hsub : insert y T ⊆ S := insert_subset hy ht
  exact (show Bars p ⊤ S ≤ L from le_sup_left)
    (has_bar (hsub a) (hsub b) hij)

lemma max_rank (hp : genericPlacement p) (hs : d < S.card) :
    finrank ℝ (Bars p G S) ≤ d*S.card - (d+1).choose 2 := by
  have sub : Bars p G S ≤ Bars p ⊤ S := bars_le fun _ hi _ hj a =>
    has_bar hi hj a.ne
  apply (Submodule.finrank_mono sub).trans
  clear sub
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.card = d+1
    · have ht := (tight_small (⊤ : SimpleGraph (Fin n)) e).mpr (fun _ _ _ _ ne => ne)
      exact (rank_bound (card_pos.mp (by omega))).trans ht.le
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have hsmall : d < (S.erase x).card := by rw [card_erase_of_mem hx];omega
    have h := ih (S.erase x) (erase_ssubset hx) hsmall
    have k := top_gain hp (notMem_erase _ _) hsmall
    rw [insert_erase hx] at k
    have hmul : d*S.card = d*(S.erase x).card + d := by
      rw [← Nat.mul_succ,card_erase_of_mem hx]
      congr 1
      omega
    have ha : d*(d+1) ≤ d*(S.erase x).card := Nat.mul_le_mul_left d hsmall
    have := clique_size d
    omega

lemma min_degree (hp : genericPlacement p) (xs : x ∈ S) (hs : d+1 < S.card)
    (h : finrank ℝ (Bars p G S) = d*S.card - (d+1).choose 2) :
    d ≤ (nbr G S x).ncard := by
  have hne : nbr G (S.erase x) x = nbr G S x := by
    ext i
    change (G.Adj x i ∧ i ∈ S.erase x) ↔ (G.Adj x i ∧ i ∈ S)
    rw [mem_erase]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  have he : d < (S.erase x).card := by rw [card_erase_of_mem xs];omega
  have a := max_rank (G := G) hp he
  have b := gain_upper (p := p) (G := G) (S := S.erase x) (x := x)
  rw [insert_erase xs,hne] at b
  have hmul : d*S.card = d*(S.erase x).card+d := by
    rw [← Nat.mul_succ,card_erase_of_mem xs]
    congr 1
    omega
  have hc := clique_size d
  have ha : d*(d+1) ≤ d*(S.erase x).card := Nat.mul_le_mul_left d he
  omega
end Mantle

namespace Mantle
open Allocation Finset
variable {n d : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {R : Fin n → Fin n → Prop} {x : Fin n}

def Wet (d : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ R, ClosedOn d S R → (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → R i j) →
    ∀ i ∈ S, ∀ j ∈ S, R i j

lemma shrink (hr : ClosedOn d S R) {T : Finset (Fin n)} (ht : T ⊆ S) :
    ClosedOn d T R := ⟨hr.diag,fun h => hr.symm h,fun W h => hr.step W (h.trans ht)⟩

lemma wet_path (hu : S.Nonempty) :
    Wet d G S ↔ Relation.ReflTransGen (completesClique d) (G.comap (loc S)) ⊤ := by
  classical
  constructor
  · intro hc
    have : Nonempty (Fin S.card) := ⟨⟨0,card_pos.mpr hu⟩⟩
    let f := Function.invFun (loc S)
    have hf : Function.LeftInverse f (loc S) := Function.leftInverse_invFun (loc S).injective
    obtain ⟨H,path,cl⟩ := maximal_path (G.comap (loc S)) d
    have he : H = ⊤ := by
      apply top_unique
      intro i j hij
      have h := hc _ (pull_closed cl f hf) (by
        intro a ha b hb h
        obtain ⟨u,rfl⟩ := exists_loc ha
        obtain ⟨v,rfl⟩ := exists_loc hb
        rw [hf u,hf v]
        exact .inr (path_le path (show (G.comap (loc S)).Adj u v from h)))
        _ (loc_mem S i) _ (loc_mem S j)
      rw [hf i,hf j] at h
      exact h.resolve_left hij
    rw [he] at path
    exact path
  intro path R hr ha i hi j hj
  have hcl : ClosedOn d univ (fun a b => R (loc S a) (loc S b)) := by
    refine ⟨fun _ => hr.diag _,fun h => hr.symm h,?_⟩
    intro W _ hw x hx y hy ne h
    apply hr.step (W.image (loc S)) (by
      intro k hk; obtain ⟨a,_,rfl⟩ := mem_image.mp hk; exact loc_mem _ _)
      ((card_image_of_injective W (loc S).injective).trans hw)
      _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) ((loc S).injective.ne ne)
    intro a ha b hb ab e g
    obtain ⟨a,haW,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hbW,rfl⟩ := mem_image.mp hb
    exact h a haW b hbW (fun eq => ab (congrArg _ eq))
      (fun v => e (v.imp (congrArg _) (congrArg _))) (fun v => g (v.imp (congrArg _) (congrArg _)))
  obtain ⟨a,rfl⟩ := exists_loc hi
  obtain ⟨b,rfl⟩ := exists_loc hj
  by_cases e : a = b
  · subst b; exact hr.diag _
  exact closed_path (G := G.comap (loc S)) (H := ⊤) hcl
    (fun i j h => ha _ (loc_mem S i) _ (loc_mem S j) h) path a b e

lemma wet_add (hn : (nbr G S x).ncard = d)
    (hw : Wet d G S) : Wet d G (insert x S) := by
  classical
  intro R hr ha
  have hc := hw R (shrink hr (subset_insert _ _)) (fun i hi j hj =>
    ha i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
  let B := (nbr G S x).toFinset
  have hb (i) (hi : i ∈ B) : G.Adj x i ∧ i ∈ S := (show i ∈ B ↔ i ∈ nbr G S x from Set.mem_toFinset).mp hi
  have h (i) (hi : i ∈ S) : R x i := by
    exact attach hr (B := B) (fun j hj => mem_insert_of_mem (hb j hj).2)
      ((Set.ncard_eq_toFinset_card' (nbr G S x)).symm.trans hn) (fun j hj k hk => hc _ (hb j hj).2 _ (hb k hk).2)
      (mem_insert_self _ _) (mem_insert_of_mem hi)
      (fun j hj => ha _ (mem_insert_self _ _) _ (mem_insert_of_mem (hb j hj).2) (hb j hj).1)
      (fun j hj => hc _ hi _ (hb j hj).2)
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|hiS <;> rcases mem_insert.mp hj with rfl|hjS
  · exact hr.diag _
  · exact h _ hjS
  · exact hr.symm (h _ hiS)
  exact hc _ hiS _ hjS
end Mantle

namespace Allocation
open Finset
variable {n d : ℕ} {S U : Finset (Fin n)} {R : Fin n → Fin n → Prop}
def joined (U S : Finset (Fin n)) (R : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  (x ∈ U → y ∈ U → R x y) ∧
  (x ∈ U → y ∉ U → ∀ k ∈ S, R x k) ∧
  (y ∈ U → x ∉ U → ∀ k ∈ S, R y k)

lemma joined_symm (hr : ClosedOn d U R) {i j : Fin n} (h : joined U S R i j) :
    joined U S R j i :=
  ⟨fun a b => hr.symm (h.1 b a),h.2.2,h.2.1⟩

lemma boundary (hr : ClosedOn d U R) (hs : S ⊆ U) (hc : S.card = d)
    (hcl : ∀ i ∈ S, ∀ j ∈ S, R i j)
    {W : Finset (Fin n)} (hw : W.card = d+2) {x y : Fin n}
    (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y)
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i=x ∧ j=y) → ¬(i=y ∧ j=x) → joined U S R i j)
    (hu : x ∈ U) (hv : y ∉ U) : ∀ k ∈ S, R x k := by
  classical
  let B := (W.erase x).erase y
  have hb (i) (hi : i ∈ B) : i ∈ W ∧ i ≠ x ∧ i ≠ y := by
    simp only [B,mem_erase] at hi
    exact ⟨hi.2.2,hi.2.1,hi.1⟩
  have he (i) (hi : i ∈ B) := h x hx i (hb i hi).1 (hb i hi).2.1.symm
    (fun e => (hb i hi).2.2 e.2) (fun e => hxy e.1)
  by_cases hbu : B ⊆ U
  · have hbc : B.card = d := by
      have h' : y ∈ W.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
      unfold B; rw [card_erase_of_mem h',card_erase_of_mem hx,hw]
      omega
    have good (i) (hi : i ∈ B) : ∀ k ∈ S, R i k :=
      (h i (hb i hi).1 y hy (hb i hi).2.2 (fun e => (hb i hi).2.1 e.1)
        (fun e => (hb i hi).2.2 e.1)).2.1 (hbu hi) hv
    intro k hk
    exact attach hr hbu hbc (fun i hi j hj =>
      attach hr hs hc hcl (hbu hi) (hbu hj) (good i hi) (good j hj)) hu (hs hk)
      (fun i hi => (he i hi).1 hu (hbu hi)) (fun i hi => hr.symm (good i hi k hk))
  obtain ⟨i,hi,hiu⟩ := not_subset.mp hbu
  exact (he i hi).2.1 hu hiu

lemma joined_closed (hr : ClosedOn d U R) (hs : S ⊆ U) (hc : S.card = d)
    (hcl : ∀ i ∈ S, ∀ j ∈ S, R i j) : ClosedOn d univ (joined U S R) := by
  refine ⟨fun i => ⟨fun _ _ => hr.diag i,fun a b => (b a).elim,fun a b => (b a).elim⟩,
    fun h => joined_symm hr h,?_⟩
  intro W _ hw x hx y hy hxy h
  refine ⟨?_,boundary hr hs hc hcl hw hx hy hxy h,
    boundary hr hs hc hcl hw hy hx hxy.symm (fun i hi j hj ij a b => h i hi j hj ij b a)⟩
  intro a b
  by_cases hwu : W ⊆ U
  · exact hr.step W hwu hw x hx y hy hxy fun i hi j hj hij n1 n2 =>
      (h i hi j hj hij n1 n2).1 (hwu hi) (hwu hj)
  obtain ⟨z,hz,hzu⟩ := not_subset.mp hwu
  have hxz : x ≠ z := fun e => hzu (e ▸ a)
  have hyz : y ≠ z := fun e => hzu (e ▸ b)
  exact attach hr hs hc hcl a b
    ((h x hx z hz hxz (fun e => hyz e.2.symm) (fun e => hxy e.1)).2.1 a hzu)
    ((h y hy z hz hyz (fun e => hxy e.1.symm) (fun e => hxz e.2.symm)).2.1 b hzu)

end Allocation
namespace Mantle
open Allocation Finset
variable {n d : ℕ} {B S : Finset (Fin n)} {x : Fin n} {R : Fin n → Fin n → Prop}

def extendR (x : Fin n) (B : Finset (Fin n)) (R : Fin n → Fin n → Prop)
    (i j : Fin n) : Prop :=
  (i ≠ x → j ≠ x → R i j) ∧ (i = x → j ≠ x → j ∈ B) ∧ (j = x → i ≠ x → i ∈ B)

lemma dry (hb : B.card = d) (hr : ClosedOn d S R)
    (hbad : ¬∀ i ∈ B, ∀ j ∈ B, R i j) : ClosedOn d (insert x S) (extendR x B R) := by
  classical
  have symm {i j} (h : extendR x B R i j) : extendR x B R j i :=
    ⟨fun a b => hr.symm (h.1 b a),h.2.2,h.2.1⟩
  refine ⟨fun i => ⟨fun _ _ => hr.diag i,fun a b => (b a).elim,fun a b => (b a).elim⟩,
    fun h => symm h,?_⟩
  intro W hw hc i hi j hj ne h
  by_cases hxx : x ∈ W
  · exfalso
    have he : ¬ W.erase x ⊆ B := by
      intro sub
      have e := card_le_card sub
      rw [card_erase_of_mem hxx,hc,hb] at e
      omega
    obtain ⟨z,hz,hzb⟩ := not_subset.mp he
    have hz' := mem_erase.mp hz
    have hm : s(x,z) = s(i,j) := by
      by_contra g
      rw [Sym2.eq_iff,not_or] at g
      exact hzb ((h x hxx z hz'.2 hz'.1.symm g.1 g.2).2.1 rfl hz'.1)
    let T := (W.erase x).erase z
    have ht (a) (ha : a ∈ T) : a ∈ W ∧ a ≠ x ∧ a ≠ z := by
      simp only [T,mem_erase] at ha
      exact ⟨ha.2.2,ha.2.1,ha.1⟩
    have adj (u) (hu : u ∈ W) (v) (hv : v ∈ W) (uv : u ≠ v)
        (e : s(u,v) ≠ s(x,z)) : extendR x B R u v := by
      rw [ne_eq,hm,Sym2.eq_iff] at e
      exact h u hu v hv uv (not_or.mp e).1 (not_or.mp e).2
    have sub : T ⊆ B := by
      intro a ha
      have p := ht a ha
      exact (adj x hxx a p.1 p.2.1.symm (by
        intro q; rcases Sym2.eq_iff.mp q with q|q
        · exact p.2.2 q.2
        exact p.2.1 q.2)).2.1 rfl p.2.1
    have eq : T = B := by
      apply eq_of_subset_of_card_le sub
      unfold T
      rw [hb,card_erase_of_mem hz,card_erase_of_mem hxx,hc]
      omega
    apply hbad
    rw [← eq]
    intro u hu v hv
    by_cases q : u = v
    · subst v; exact hr.diag _
    have p := ht u hu
    have r := ht v hv
    exact (adj u p.1 v r.1 q (by
      intro a; rcases Sym2.eq_iff.mp a with a|a
      · exact p.2.1 a.1
      exact p.2.2 a.1)).1 p.2.1 r.2.1
  have hne (k) (hk : k ∈ W) : k ≠ x := fun e => hxx (e ▸ hk)
  have hsub : W ⊆ S := fun k hk => (mem_insert.mp (hw hk)).resolve_left (hne k hk)
  exact ⟨fun _ _ => hr.step W hsub hc i hi j hj ne (fun a ha b hb ab v w =>
    (h a ha b hb ab v w).1 (hne a ha) (hne b hb)),fun e => (hne i hi e).elim,fun e => (hne j hj e).elim⟩
end Mantle

namespace Mantle
open Allocation Finset
variable {n d : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {x : Fin n}

lemma wet_erase (hx : x ∉ S) (hn : (nbr G S x).ncard = d)
    (hw : Wet d G (insert x S)) : Wet d G S := by
  classical
  intro R hr ha i hi j hj
  let B := (nbr G S x).toFinset
  have hB (k) : k ∈ B ↔ G.Adj x k ∧ k ∈ S := (show k ∈ B ↔ k ∈ nbr G S x from Set.mem_toFinset)
  have sub : B ⊆ S := fun k hk => ((hB k).mp hk).2
  have hc : B.card = d := (Set.ncard_eq_toFinset_card' (nbr G S x)).symm.trans hn
  have hne {k} (hk : k ∈ S) : k ≠ x := fun e => hx (e ▸ hk)
  by_cases good : ∀ u ∈ B, ∀ v ∈ B, R u v
  · have e := hw _ (shrink (joined_closed hr sub hc good) (subset_univ (insert x S))) (by
      intro a h1 b h2 hab
      refine ⟨fun a' b' => ha _ a' _ b' hab,?_,?_⟩
      · intro hu hv
        have hbx := (mem_insert.mp h2).resolve_right hv
        exact good a ((hB a).mpr ⟨hbx ▸ hab.symm,hu⟩)
      intro hv hu
      have hax := (mem_insert.mp h1).resolve_right hu
      exact good b ((hB b).mpr ⟨hax ▸ hab,hv⟩))
      i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    exact e.1 hi hj
  have e := hw _ (dry hc hr good) (by
    intro a h1 b h2 hab
    have h1' := mem_insert.mp h1
    have h2' := mem_insert.mp h2
    exact ⟨fun a' b' => ha _ (h1'.resolve_left a') _ (h2'.resolve_left b') hab,
      fun he h => (hB b).mpr ⟨he ▸ hab,h2'.resolve_left h⟩,
      fun he h => (hB a).mpr ⟨he ▸ hab.symm,h1'.resolve_left h⟩⟩)
    i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
  exact e.1 (hne hi) (hne hj)
end Mantle

namespace Mantle
open Allocation Finset Module
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n} {w : Bool}

def Ranked (d : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ p : Fin n → Fin d → ℝ, genericPlacement p →
    finrank ℝ (Bars p G S) = d*S.card - (d+1).choose 2

def Good (d : ℕ) (w : Bool) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  Tight d G S ∧ (if w then Wet d G S else Ranked d G S)

lemma induced_rank (hs : S.Nonempty) :
    Ranked d G S ↔ rigidAt d (G.comap (loc S)) := by
  constructor
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := extend_placement (loc S) (loc S).injective p hp
    exact (local_rank hs).symm.trans (h q hq)
  intro h p hp
  rw [local_rank hs]
  exact h _ (hp.comp (Prod.map (loc S) (id : Fin d → Fin d))
    ((loc S).injective.prodMap Function.injective_id))

lemma induced_good (hs : S.Nonempty) :
    Good d w G S ↔ graphClass d w (G.comap (loc S)) := by
  unfold Good Tight
  rw [card_edges,wet_path hs,induced_rank hs]
  cases w <;> rfl

lemma univ_good : Good d w G univ ↔ graphClass d w G := by
  have h : Wet d G univ ↔ Relation.ReflTransGen (completesClique d) G ⊤ := by
    constructor
    · intro he
      obtain ⟨H,path,cl⟩ := maximal_path G d
      have htop : H = ⊤ := by
        apply top_unique
        intro i j hij
        exact (he _ cl (fun _ _ _ _ h => .inr (path_le path h))
          i (mem_univ _) j (mem_univ _)).resolve_left hij
      rw [htop] at path
      exact path
    intro path R hr ha i _ j _
    by_cases e : i = j
    · subst j; exact hr.diag _
    exact closed_path (H := ⊤) hr (fun a b => ha a (mem_univ _) b (mem_univ _)) path i j e
  unfold Good Tight Ranked
  simp only [univ_edges,card_univ,Fintype.card_fin,h,all_rank]
  cases w <;> rfl

lemma Good.ranked (hg : Good d w G S) (hs : d < S.card) : Ranked d G S := by
  cases w with
  | false => exact hg.2
  | true =>
    have hne := card_pos.mp (show 0 < S.card by omega)
    have h := (induced_good hne).mp hg
    apply (induced_rank hne).mpr
    apply rigid_of_sat hs
    change _ ∧ Relation.ReflTransGen (completesClique d) _ _ at h
    exact ⟨h.2,by simpa using h.1⟩

lemma Good.degree (hg : Good d w G S) (hs : d+1 < S.card) (hx : x ∈ S) :
    d ≤ (nbr G S x).ncard := by
  obtain ⟨p,hp⟩ := generic_exists n d
  exact min_degree hp hx hs (hg.ranked (by omega) p hp)

lemma tight_ranked_insert (hs : d < S.card) (hx : x ∉ S)
    (hn : (nbr G S x).ncard = d) :
    Ranked d G (insert x S) ↔ Ranked d G S := by
  have ha : d*(d+1) ≤ d*S.card := Nat.mul_le_mul_left d hs
  have hb := clique_size d
  have hc : d < n := hs.trans_le (by simpa using card_le_univ S)
  constructor
  · intro he p hp
    have h := he p hp
    rw [card_insert_of_notMem hx,Nat.mul_succ] at h
    have hi := gain_upper (p := p) (G := G) (x := x) (S := S)
    rw [hn] at hi
    exact le_antisymm (max_rank hp hs) (by omega)
  intro he p hp
  have hi := gain_lower (G := G) hp hc hx
  rw [hn,min_self,he p hp] at hi
  refine le_antisymm (max_rank hp (by rw [card_insert_of_notMem hx];omega)) ?_
  rw [card_insert_of_notMem hx,Nat.mul_succ]
  omega

lemma good_insert (hs : d < S.card) (hx : x ∉ S)
    (hn : (nbr G S x).ncard = d) : Good d w G (insert x S) ↔ Good d w G S := by
  unfold Good
  rw [tight_insert G hx hs hn,tight_ranked_insert hs hx hn,show Wet d G (insert x S) ↔ Wet d G S
    from ⟨wet_erase hx hn,wet_add hn⟩]
end Mantle

namespace Mantle
open Finset
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {C S : Finset (Fin n)}
    {t : Equiv.Perm (Fin n)} {x : Fin n}

def beforeSet (S C : Finset (Fin n)) (t : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  S.filter fun j => j ∈ C ∨ t j < t i

def OrderOK (d : ℕ) (G : SimpleGraph (Fin n)) (S C : Finset (Fin n))
    (t : Equiv.Perm (Fin n)) : Prop :=
  ∀ i ∈ S, i ∉ C → (nbr G (beforeSet S C t i) i).ncard = d

lemma univ_order : mantle d G C ↔ ∃ t, OrderOK d G univ C t := by
  have he (t : Equiv.Perm (Fin n)) (i : Fin n) :
      nbr G (beforeSet univ C t i) i = {j | G.Adj i j ∧ (j ∈ C ∨ t j < t i)} := by
    ext j; simp [nbr,beforeSet]
  simp only [mantle,OrderOK,mem_univ,true_implies,he]

lemma put_last (t : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ u : Equiv.Perm (Fin n), (∀ i, i ≠ x → u i < u x) ∧
      ∀ i j, i ≠ x → j ≠ x → (u i < u j ↔ t i < t j) := by
  classical
  let f := fun i => if i = x then n else (t i).val
  let u := (Tuple.sort f).symm
  have h {i j} (e : f i < f j) : u i < u j := by
    by_contra! a
    have b := Tuple.monotone_sort f a
    simp only [Function.comp_apply,u,Equiv.apply_symm_apply] at b
    exact e.not_ge b
  refine ⟨u,fun i hi => h (by simp [f,hi]),?_⟩
  intro i j hi hj
  constructor
  · intro ij
    have ne : t i ≠ t j := t.injective.ne (fun e => ij.ne (congrArg u e))
    rcases ne.lt_or_gt with a|a
    · exact a
    exact (ij.not_ge (h (show f j < f i by simpa [f,hi,hj] using a)).le).elim
  exact fun a => h (by simpa [f,hi,hj] using a)

lemma order_add (sub : C ⊆ S) (h : OrderOK d G S C t) (hx : x ∉ S)
    (hn : (nbr G S x).ncard = d) :
    ∃ u, OrderOK d G (insert x S) C u := by
  obtain ⟨u,hu,he⟩ := put_last t x
  have ne {i} (hi : i ∈ S) : i ≠ x := fun e => hx (e ▸ hi)
  refine ⟨u,?_⟩
  intro i hi ho
  rcases mem_insert.mp hi with rfl|hi'
  · have e : beforeSet (insert i S) C u i = S := by
      ext j
      rw [beforeSet,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl|a,b⟩
        · exact (ho (b.resolve_right (lt_irrefl _))).elim
        exact a
      exact fun a => ⟨.inr a,.inr (hu j (ne a))⟩
    rwa [e]
  have b := ne hi'
  have e : beforeSet (insert x S) C u i = beforeSet S C t i := by
    ext j
    rw [beforeSet,beforeSet,mem_filter,mem_filter,mem_insert]
    by_cases a : j = x
    · subst j
      by_cases xc : x ∈ C
      · exact False.elim (hx (sub xc))
      simp [xc,hx,(hu i b).not_gt]
    simp [a,he _ _ a b]
  rw [e]
  exact h i hi' ho

lemma order_remove (h : OrderOK d G S C t) (hx : x ∈ S \ C)
    (hm : ∀ i ∈ S \ C, t i ≤ t x) :
    (nbr G (S.erase x) x).ncard = d ∧ OrderOK d G (S.erase x) C t := by
  obtain ⟨hxs,hxc⟩ := mem_sdiff.mp hx
  have he : beforeSet S C t x = S.erase x := by
    ext j
    rw [beforeSet,mem_filter,mem_erase]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨fun e => by subst j; exact hxc (b.resolve_right (lt_irrefl _)),a⟩
    rintro ⟨ne,a⟩
    exact ⟨a,or_iff_not_imp_left.mpr (fun e =>
      lt_of_le_of_ne (hm _ (mem_sdiff.mpr ⟨a,e⟩)) (t.injective.ne ne))⟩
  refine ⟨he ▸ h x hxs hxc,?_⟩
  intro i hi e
  have hi' := (mem_erase.mp hi).2
  have le := hm _ (mem_sdiff.mpr ⟨hi',e⟩)
  have he' : beforeSet (S.erase x) C t i = beforeSet S C t i := by
    ext j
    simp only [beforeSet,mem_filter,mem_erase]
    by_cases hj : j = x
    · subst j; simp [hxc,le.not_gt]
    simp [hj]
  rw [he']
  exact h _ hi' e
end Mantle

namespace Mantle
open Finset
variable {n d : ℕ} {C : Finset (Fin n)} {G H : SimpleGraph (Fin n)} {w : Bool}

lemma core_sub (hm : mantle d G C) {A : Set (Fin n)}
    (ha : ∀ i ∈ A, d+1 ≤ (G.neighborSet i ∩ A).ncard) : A ⊆ ↑C := by
  classical
  obtain ⟨t,ht⟩ := hm
  by_contra h
  obtain ⟨i,hi,hc⟩ := Set.not_subset.mp h
  let D := A.toFinset \ C
  have hd : i ∈ D := mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hi,hc⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image D t ⟨i,hd⟩
  have hxA : x ∈ A := Set.mem_toFinset.mp (mem_sdiff.mp hx).1
  have sub : G.neighborSet x ∩ A ⊆ {j | G.Adj x j ∧ (j ∈ C ∨ t j < t x)} := by
    intro j hj
    have hjx : G.Adj x j := hj.1
    refine ⟨hjx,or_iff_not_imp_left.mpr fun h' => ?_⟩
    have hjD : j ∈ D := mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hj.2,h'⟩
    exact lt_of_le_of_ne (hmax j hjD) (t.injective.ne hjx.ne.symm)
  have hle := (ha _ hxA).trans (Set.ncard_le_ncard sub)
  rw [ht x (mem_sdiff.mp hx).2] at hle
  omega

theorem core_eq (a : seed d w G C) (hm : mantle d G C) :
    actualCore d G = (if C.card = d+1 then ∅ else (C : Set (Fin n))) := by
  classical
  ext i
  split
  next h =>
    simp only [Set.mem_empty_iff_false,iff_false]
    rintro ⟨A,hi,ha⟩
    have sub := core_sub hm ha
    have hle : G.neighborSet i ∩ A ⊆ ((C : Set (Fin n)) \ {i}) :=
      fun j hj => ⟨sub hj.2,(show G.Adj i j from hj.1).ne.symm⟩
    have hc := (ha i hi).trans (Set.ncard_le_ncard hle)
    have hlt := Set.ncard_sdiff_singleton_lt_of_mem (sub hi)
    rw [Set.ncard_coe_finset,h] at hlt
    exact hc.not_gt hlt
  next h =>
    constructor
    · rintro ⟨A,hi,ha⟩
      exact core_sub hm ha hi
    intro hi
    exact ⟨C,hi,(a.resolve_left (fun e => h e.1)).2.2⟩

theorem same_order (hm : mantle d G C)
    (eq : ∀ i ∉ C, ∀ j, G.Adj i j ↔ H.Adj i j) : mantle d H C := by
  obtain ⟨t,ht⟩ := hm
  refine ⟨t,fun i hi => ?_⟩
  simp_rw [← eq i hi]
  exact ht i hi
end Mantle

namespace Mantle
open Finset
variable {n d : ℕ} {C S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {w : Bool}

lemma seed_good (h : seed d w G C) : d < C.card ∧ Good d w G C := by
  rcases h with ⟨hc,h⟩|⟨hc,h,_⟩
  · have hl : d < C.card := by omega
    have ht := (tight_small G hc).mpr h
    have hw : Wet d G C := by
      intro R hr ha i hi j hj
      by_cases e : i = j
      · subst j; exact hr.diag _
      exact ha i hi j hj (h i hi j hj e)
    have hw' : Good d true G C := ⟨ht,hw⟩
    refine ⟨hl,?_⟩
    cases w
    · exact ⟨ht,hw'.ranked hl⟩
    exact hw'
  have ne := card_pos.mp (show 0 < C.card by omega)
  exact ⟨by omega,(induced_good ne).mpr h⟩

lemma peel {S : Finset (Fin n)} (hs : d < S.card) (hg : Good d w G S) :
    ∃ C ⊆ S, seed d w G C ∧ ∃ t, OrderOK d G S C t := by
  classical
  by_cases stop : seed d w G S
  · exact ⟨S,Subset.rfl,stop,Equiv.refl _,fun _ hi hn => (hn hi).elim⟩
  have hlarge : d+1 < S.card := by
    by_contra! hn
    have he : S.card = d+1 := by omega
    exact stop (.inl ⟨he,(tight_small G he).mp hg.1⟩)
  have hlow : ¬∀ i ∈ S, d+1 ≤ (nbr G S i).ncard := by
    intro h
    exact stop (.inr ⟨hlarge,(induced_good (card_pos.mp (by omega))).mp hg,h⟩)
  push Not at hlow
  obtain ⟨x,hx,low⟩ := hlow
  have he : (nbr G S x).ncard = d := by
    have := hg.degree hlarge hx
    omega
  have ne : nbr G (S.erase x) x = nbr G S x := by
    ext i
    change (G.Adj x i ∧ i ∈ S.erase x) ↔ (G.Adj x i ∧ i ∈ S)
    rw [mem_erase]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  have hl : d < (S.erase x).card := by rw [card_erase_of_mem hx];omega
  have hd : (nbr G (S.erase x) x).ncard = d := by rw [ne,he]
  have hg' : Good d w G (S.erase x) :=
    (good_insert hl (notMem_erase _ _) hd).mp (by rwa [insert_erase hx])
  obtain ⟨C,hc,a,t,b⟩ := peel hl hg'
  refine ⟨C,hc.trans (erase_subset _ _),a,?_⟩
  have ho := order_add hc b (notMem_erase _ _) hd
  rwa [insert_erase hx] at ho
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hx

lemma grow {S : Finset (Fin n)} (hc : C ⊆ S) (a : seed d w G C)
    (t : Equiv.Perm (Fin n)) (h : OrderOK d G S C t) : Good d w G S := by
  classical
  by_cases eq : S = C
  · subst S; exact (seed_good a).2
  have hn : (S \ C).Nonempty := by
    obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬ S ⊆ C from fun e => eq (Subset.antisymm e hc))
    exact ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image _ t hn
  have hsub : C ⊆ S.erase x := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ hi),hc hi⟩
  obtain ⟨hd,ho⟩ := order_remove h hx hmax
  have he := grow hsub a t ho
  have hlt := (seed_good a).1.trans_le (card_le_card hsub)
  have hnew := (good_insert hlt (notMem_erase _ _) hd).mpr he
  rwa [insert_erase (mem_sdiff.mp hx).1] at hnew
termination_by S.card
decreasing_by exact card_erase_lt_of_mem (mem_sdiff.mp hx).1

lemma of_mantle (a : seed d w G C) (h : mantle d G C) : graphClass d w G := by
  obtain ⟨t,ht⟩ := univ_order.mp h
  exact univ_good.mp (grow (subset_univ _) a t ht)

end Mantle
