module
public import OAI.NumberTheory.RankCircuits.Marker.Shear
public import OAI.NumberTheory.RankCircuits.Marker.Passage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq
open Matrix

open Sync

theorem voice_single (i : Marker) (r : ℝˢ) : voice (hsingle i r) ≤ 1 := by
  standardize
  norm_cast
  rw [← Nat.card_fin 1]
  apply Nat.card_le_card_of_injective (fun _ => (0 : Fin 1))
  rintro ⟨x,h⟩ ⟨y,k⟩
  simp [Pi.single_apply] at h k
  intro; exact Subtype.ext (h.1.trans k.1.symm)

theorem score_duolog {k : ℕˢ} {i j : Marker} {r : ℝˢ}
    (ne : i ≠ j) (hi : i ∈ pool k) (hj : j ∈ pool k) (cap : |r| ≤ noteCap) :
    ScoreOK k scoreBudget (duolog i j r) := by
  refine ⟨(voice_sub ..).trans ?_,duolog_total ..,fun p hp => ?_,fun p => ?_⟩
  · trop [voice_single i r,voice_single j r]
  · rw [duolog_rest (show p ≠ i by rintro rfl; contradiction)
      (show p ≠ j by rintro rfl; contradiction)]
  · by_cases a : p = i
    · rw [a,duolog_i ne]; exact cap
    by_cases b : p = j
    · rw [b,duolog_j ne,abs_neg]; exact cap
    rw [duolog_rest a b]; trop

section
variable {I : Obj} [HIdx I] {i j : I}

open Classical in
theorem slider_entry (ne : i ≠ j) (t : ℝˢ) (p q : I) :
    hm (slider i j t) p q =
      (if p=q then 1 else 0) + (if p=i ∧ q=j then t else 0) := by
  rw [hm_slider ne]
  standardize
  by_cases a : p=i
  · subst p; simp [Pi.single_apply,eq_comm]
  by_cases b : p=j
  · subst p; simp [a, Pi.single_apply, @eq_comm _ q j]
  simp [a,b, Pi.single_apply,@eq_comm _ q p]
end

open Classical in
private theorem hone {I : Obj} [HIdx I] (i j : I) :
    (1 : HMatrix I I ℝ) i j = if i=j then 1 else 0 := by
  rw [← hm_one,hm_one_apply]

theorem slider_mark {i j : Marker} (ne : i ≠ j) (t : ℝˢ) :
    slider (markCol i) (markCol j) t = wide (slider i j t) := by
  classical
  apply hm_injective
  apply HMatrix.ext
  intro p q
  rw [slider_entry (show markCol i ≠ markCol j by simpa),wide]
  rcases col_cases p with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;>
    rcases col_cases q with ⟨q,rfl⟩ | ⟨q,rfl⟩
  all_goals simp [slider_entry ne,hone,(markCol_ne_bitCol _ _).symm]

@[internal] def fleck (i : Marker) (j : Bit) (t : ℝˢ) : HMatrix Marker Bit ℝ :=
  ★(Matrix.single i j t)

open Classical in
theorem fleck_entry (i : Marker) (j : Bit) (t : ℝˢ) (p q) :
    fleck i j t p q = if p=i ∧ q=j then t else 0 := by
  standardize; simp [Matrix.single,eq_comm]

theorem fleck_mod (i : Marker) (j : Bit) {t : ℝˢ} (h : gS.Mod t) :
    gS.Mod (hfrob (fleck i j t)) := by
  refine hfrob_mod (by trop) (by trop) fun p q => ?_
  rw [fleck_entry]; split <;> trop

theorem slider_bit (i : Marker) (j : Bit) (t : ℝˢ) :
    slider (markCol i) (bitCol j) t = bitShear (fleck i j t) := by
  classical
  apply hm_injective
  apply HMatrix.ext
  intro p q
  rw [slider_entry (markCol_ne_bitCol i j),bitShear]
  rcases col_cases p with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;>
    rcases col_cases q with ⟨q,rfl⟩ | ⟨q,rfl⟩
  all_goals simp [fleck_entry,hone,(markCol_ne_bitCol _ _).symm]

/-- Reference state requirements for sweeping shear cost. -/
def Onset {A : Arena topS} {V : A.Obj} (P : Play V) (X : V.Pt) : Prop :=
  Steady P 0 X ∧
  (∀ s d, Realizes s (bitShear d) → gS.Tiny (len X (P s X))) ∧
  (∀ i j : Marker, i ≠ j → ∀ r : ℝˢ, 0 ≤ r → r ≤ 2*(hsqrt m)⁻¹ →
    lap P X X (duolog i j r) ≼ m⁻¹)

theorem Onset.slide {A : Arena topS} {V : A.Obj} {P : Play V} {X : V.Pt}
    (h : Onset P X) (i : Marker) (j : Col) (ne : markCol i ≠ j) :
    ∃ s : Move, Realizes s (slider (markCol i) j (hsqrt m)⁻¹) ∧
      dsq X (P s X) ≼ m⁻¹ := by
  rcases col_cases j with ⟨j,rfl⟩ | ⟨j,rfl⟩
  case inr =>
    rw [slider_bit]
    have r := realizes_splash (fleck i j (hsqrt m)⁻¹) (fleck_mod _ _ (by trop))
    exact ⟨_,r,by trop only [h.2.1 _ _ r]⟩
  have d : i ≠ j := mt (congrArg markCol) ne
  rw [slider_mark d]
  obtain ⟨r,p,q,u,v,a,b,e⟩ := slider_factors d (hsqrt m)⁻¹ (by trop)
  rw [e]
  have ok := score_duolog d (mem_pool_zero _) (mem_pool_zero _)
    (show |r| ≤ noteCap by trop)
  rw [wide_mul,wide_mul]
  let D := duolog i j r
  have U := realizes_follow_turn a
  have Vv := realizes_follow_turn b
  refine ⟨follow u * strike D * follow v,
    (U.mul (strike_realizes ok)).mul Vv, ?_⟩
  have off (w : HGL Marker ℝ) : FixedOff (pool 0) w := by
    intro k l h; simp at h
  have u0 := h.1.turn U a (off _)
  have v0 := h.1.turn Vv b (off _)
  have cost : dsq X (P (strike D) X) ≼ m⁻¹ := h.2.2 i j d r p q
  have tri (s t : Move) : len X (P (s*t) X) ≤ len X (P s X) + len X (P t X) := by
    have z := len_tri X (P s X) (P s (P t X))
    rw [len_aut] at z
    rw [map_mul, Arena.Obj.Iso.mul_apply]
    exact z
  trop only [cost,u0,v0,tri (follow u) (strike D),tri (follow u * strike D) (follow v)]

end OAI.NumberTheory.RankCircuits.Igneous
