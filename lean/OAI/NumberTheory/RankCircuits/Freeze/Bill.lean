module

public import OAI.NumberTheory.RankCircuits.Freeze.Watch
public import OAI.NumberTheory.RankCircuits.Grid.ClearBlock
public import OAI.NumberTheory.RankCircuits.Freeze.SpectrumWard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square


variable (E : Env)

@[internal] def groupOrder : ℕˢ := hcard (Sensor E)

@[scoped trop_trigger hlog]
theorem groupOrder_log :
    hlog (groupOrder E) = std ((E.r + 2 : ℕ) : ℝ) * (2 * hlog (master E)) := by
  standardize
  rw [Nat.card_eq_fintype_card, Keys.board_card]
  simp [Real.log_pow]

theorem groupOrder_pos : 0 < groupOrder E := by
  standardize; exact Nat.card_pos

@[scoped trop_trigger hlog]
theorem groupOrder_cost : 0 ≤ hlog (groupOrder E) := by
  have p := groupOrder_pos E
  standardize with p; exact Real.log_nonneg (by exact_mod_cast p)

@[internal] def denom : ℕˢ := groupOrder E * purge E watchN

@[internal] def bill : (field E).K := (field E).nn (denom E)

@[internal] def fee : ℝˢ := 2*hlog (groupOrder E) + apron E watchN

theorem denom_pos : 0 < denom E := by
  have p := groupOrder_pos E
  standardize with p; exact Nat.mul_pos p (E.purge_pos _)

@[scoped trop_trigger fee]
theorem fee_size : 0 ≤ fee E ∧ fee E ≺ Q 211 := by unfold fee; trop

@[scoped trop_trigger hlog]
theorem denom_bill : 0 ≤ hlog (denom E) ∧ hlog (denom E) ≤ fee E := by
  have he : hlog (denom E) = hlog (groupOrder E) + hlog (purge E watchN) := by
    have p := groupOrder_pos E
    standardize with p
    rw [Nat.cast_mul,Real.log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (E.purge_pos _)))]
  rw [he,fee]
  exact ⟨add_nonneg (groupOrder_cost E) (purge_log _ _).1,
    add_le_add (by linarith only [groupOrder_cost E]) (purge_log _ _).2⟩

theorem bill_whole : NF.Whole (bill E) := by standardize; exact isIntegral_natCast _

@[scoped trop_trigger NF.home]
theorem bill_home : 0 ≤ NF.home (bill E) ∧ NF.home (bill E) ≤ fee E := by
  refine ⟨?_,le_trans ?_ (denom_bill E).2⟩
  · standardize; exact house_nonneg _
  · have p := denom_pos E
    standardize with p
    refine house_le.mpr ⟨Real.log_nonneg (by exact_mod_cast p), fun σ => ?_⟩
    rw [map_natCast, Complex.norm_natCast, Real.exp_log (by positivity)]

namespace Console

variable {E} {L : Obj.{0}} (A : Console E L)

/-- Unpacked cost certificate. -/
theorem mat_clear [f : HFinite L] {u : Wave E} {r} (h : Watch r u) :
    NF.Clears (A.mat u) (bill E) (fee E + pencilWidth*r) := by
  have g : 0 ≤ pencilWidth*r := mul_nonneg (by trop) h.nonneg
  standardize with f g h
  classical
  let := Fintype.ofFinite L
  have m := (Keys.spec A).ward_clear g h.2
  rw [Keys.spec_mat] at m
  rw [Nat.card_eq_fintype_card]
  exact m

variable {C : Obj.{0}}

@[internal] def mats (u : C ⟶ᵢ Wave E) : C ⟶ᵢ (field E).mat L L :=
  ★(fun c => Keys.mat A (u c))

theorem mats_apply (u : C ⟶ᵢ Wave E) (c : C) : A.mats u c = A.mat (u c) := by
  standardize; rfl

theorem cast_bundle (u : C ⟶ᵢ Wave E) :
    A.cast u = (field E).bundle (A.mats u) := by standardize; rfl

variable [HFinite L] [HFinite C]

theorem cast_hawser {u v : C ⟶ᵢ Wave E} {P : Pas.zMat C}
    (h : ∀ i j, P i j ≠ 0 → u j = v i) :
    (field E).hawser L P * A.cast u = A.cast v * (field E).hawser L P := by
  rw [cast_bundle,cast_bundle]
  apply NF.hawser_slide
  intro i j he
  rw [mats_apply,mats_apply,h i j he]

theorem cast_clear [Nonempty C] {u : C ⟶ᵢ Wave E} {r} (h : ∀ i, Watch r (u i)) :
    NF.Clears (A.cast u) (bill E) (fee E + pencilWidth*r) := by
  rw [cast_bundle]
  apply NF.clears_bundle
  intro i
  rw [mats_apply]
  exact A.mat_clear (h i)

end Console
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
