import FiveSmallReference
import FiveSmallCoordinates

open Matrix BigOperators

namespace EB93

theorem frozen_five_two_copies : FrozenFive 2 := by
  obtain ⟨M,hM,hscore⟩ := five_square_root_attains 2
  change frozenSuccess 2 polygonFive M = (fiveReferenceTrace 2/5)^2 at hscore
  rw [five_reference_score_two] at hscore
  exact ⟨M,hM,fun v hv E hE => hscore ▸ five_second_copy_upper v hv E hE⟩

theorem frozen_five_three_copies : FrozenFive 3 := by
  obtain ⟨M,hM,hscore⟩ := five_square_root_attains 3
  change frozenSuccess 3 polygonFive M = (fiveReferenceTrace 3/5)^2 at hscore
  rw [five_reference_score_three] at hscore
  exact ⟨M,hM,fun v hv E hE => hscore ▸ five_third_copy_upper v hv E hE⟩

theorem frozen_five_up_to_three (k : ℕ) (hk : 0 < k) (hk' : k ≤ 3) : FrozenFive k := by
  have h : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases h with rfl | rfl | rfl
  · exact frozen_five_one_copy
  · exact frozen_five_two_copies
  · exact frozen_five_three_copies

end EB93
