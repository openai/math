module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
public import OAI.NumberTheory.Langlands.Witt.FrameZPow

/-! # Shifting tags by Frobenius -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K

namespace Tags

lemma frob_zpow_mem_depth (i : ℤ) {x : R} {s : ℝ} :
    (Frame.frob ^ i) x ∈ depth p K ((p : ℝ)^i*s) ↔ x ∈ depth p K s := by
  unfold depth
  rw [mul_div_assoc, Frame.frob_zpow_mem_ideal]

lemma frob_zpow_mem_integralDepth (i : ℤ) {x : A} {s : ℝ} :
    (Witt.frob ^ i) x ∈ integralDepth p K ((p : ℝ)^i*s) ↔ x ∈ integralDepth p K s := by
  unfold integralDepth
  rw [mul_div_assoc, frob_zpow_mem_bracket]

end Tags

namespace Tag

/-- Shift tag by a power of Frobenius. -/
def F (i : ℤ) (t : Tag p K) : Tag p K where
  α := (Witt.frob ^ i) t.α
  deep := by
    obtain ⟨s, hs, e⟩ := t.deep
    have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
    exact ⟨_, mul_pos (zpow_pos hp i) hs,
      by simpa only [map_sub, map_natCast] using (Tags.frob_zpow_mem_integralDepth i).mpr e⟩

variable (i j : ℤ) (t : Tag p K)

lemma F_α : (F i t).α = (Witt.frob ^ i) t.α := rfl

@[simp] lemma F_zero : F 0 t = t :=
  Tag.ext (by rw [F_α, zpow_zero]; rfl)

lemma F_add : F (i+j) t = F i (F j t) :=
  Tag.ext (by rw [F_α, zpow_add]; rfl)

lemma F_z :
    Units.map (Frame.frob ^ i).toRingHom.toMonoidHom t.z = (F i t).z :=
  Units.ext (Frame.frob_zpow_algebraMap i t.α)

lemma F_residual : F i (residual p K) = residual p K :=
  Tag.ext (map_natCast (Witt.frob ^ i) p)

lemma F_standard (q : unitBall K) (hq : ‖q‖ < 1)
    (h' : ‖(AG.pfrobEquiv _ p ^ i) q‖ < 1) :
    F i (standard p q hq) = standard p _ h' :=
  Tag.ext (by rw [F_α, standard_α, standard_α, map_sub, map_natCast, frob_zpow_teichmuller])

end Tag
end OAI.NumberTheory.Langlands.LatticeModifications
