import Mathlib

def rigidityMatrix {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    Matrix {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} (Fin n × Fin d) ℝ :=
  fun e z =>
    if z.1 = e.val.1 then p e.val.1 z.2 - p e.val.2 z.2
    else if z.1 = e.val.2 then p e.val.2 z.2 - p e.val.1 z.2
    else 0

def rankRigid {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) : Prop :=
  (rigidityMatrix G p).rank = d * n - Nat.choose (d + 1) 2

def completesClique {n : ℕ} (d : ℕ) (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ v w, H.Adj v w ↔ G.Adj v w ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x)) ∧
    ∃ S : Finset (Fin n), S.card = d + 2 ∧ x ∈ S ∧ y ∈ S ∧
      ∀ v ∈ S, ∀ w ∈ S, v ≠ w → H.Adj v w

def minRigidGraphs (d n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | G.edgeSet.ncard = d * n - Nat.choose (d + 1) 2 ∧
    ∀ p : Fin n → Fin d → ℝ,
      AlgebraicIndependent ℚ (fun z : Fin n × Fin d => p z.1 z.2) → rankRigid G p}

def graphClass {n : ℕ} (d : ℕ) (weak : Bool) (G : SimpleGraph (Fin n)) : Prop :=
  if weak then
    G.edgeSet.ncard = d*n - Nat.choose (d+1) 2 ∧
    Relation.ReflTransGen (completesClique d) G ⊤
  else G ∈ minRigidGraphs d n

def seed {n : ℕ} (d : ℕ) (weak : Bool) (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) : Prop :=
  (C.card = d+1 ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) ∨
  (d+1 < C.card ∧ graphClass d weak (G.comap (C.orderEmbOfFin rfl)) ∧
    ∀ i ∈ C, d+1 ≤ (G.neighborSet i ∩ (C : Set (Fin n))).ncard)

def mantle {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∃ t : Fin n ≃ Fin n, ∀ i ∉ C,
    ({j | G.Adj i j ∧ (j ∈ C ∨ t j < t i)} : Set (Fin n)).ncard = d

def actualCore {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Set (Fin n) :=
  {v | ∃ S : Set (Fin n), v ∈ S ∧ ∀ i ∈ S, d+1 ≤ (G.neighborSet i ∩ S).ncard}

def wishpool_target_prop : Prop :=
  ∀ d n : ℕ, 2 ≤ d → d+1 ≤ n → ∀ weak : Bool, ∀ G : SimpleGraph (Fin n),
    (graphClass d weak G ↔ ∃ C, seed d weak G C ∧ mantle d G C) ∧
    ∀ C, seed d weak G C → mantle d G C →
      actualCore d G = (if C.card = d+1 then ∅ else (C : Set (Fin n))) ∧
      ∀ w : Bool, ∀ H : SimpleGraph (Fin n), seed d w H C →
        (∀ i ∉ C, ∀ j, G.Adj i j ↔ H.Adj i j) →
        mantle d H C ∧ graphClass d w H