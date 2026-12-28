import Target
import MantleProof

open Mantle in
theorem wishpool_solution : wishpool_target_prop := by
  intro d n _ hn w G
  constructor
  · constructor
    · intro hg
      obtain ⟨C,_,h,ho⟩ := peel (by simpa using hn : d < (Finset.univ : Finset (Fin n)).card)
        (univ_good.mpr hg)
      exact ⟨C,h,univ_order.mpr ho⟩
    rintro ⟨C,h,hm⟩
    exact of_mantle h hm
  intro C h hm
  refine ⟨core_eq h hm,?_⟩
  intro b H seedH e
  have h' := same_order hm e
  exact ⟨h',of_mantle seedH h'⟩
