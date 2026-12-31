module

public import OAI.NumberTheory.Langlands.Witt.FrameResidue
import OAI.NumberTheory.Langlands.Witt.Frame.FrameUnit
import OAI.NumberTheory.Langlands.Witt.Laurent.Order
import OAI.NumberTheory.Langlands.Witt.Frame.FrameFil

/-!
# Local structure of ring of frames
-/

namespace OAI.NumberTheory.Langlands.Witt.Frame

public section

section
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

local notation "L" => Laurent p (unitBall R)
local notation "J" => Laurent.bracket p R

local notation "A" => WittVector p (unitBall R)

lemma ideal_le_jacobson {s : ℝ} (hs : 0 < s) :
    ideal p R s ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  exact isUnit_of_sub_mem hs (by simpa using Ideal.mul_mem_right y _ hx) isUnit_one

lemma isUnit_tag (q : unitBall R) (hq : ‖q‖ < 1) :
    IsUnit (algebraMap A (Frame p R) (p - WittVector.teichmuller p q)) := by
  obtain ⟨s,hs,h⟩ := teichmuller_small (p := p) hq
  apply isUnit_of_sub_mem hs _ p_isUnit
  rw [map_sub, map_natCast, sub_right_comm, sub_self, zero_sub]
  exact Submodule.neg_mem _ (algebraMap_mem_ideal.mpr h)

lemma mul_tag_mem_bracket (q : unitBall R) (hq : ‖q‖ < 1) (x : A) (s : ℝ) :
    (p - WittVector.teichmuller p q) * x ∈ bracket p R s ↔ x ∈ bracket p R s := by
  rw [← algebraMap_mem_ideal, ← algebraMap_mem_ideal (a := x), map_mul]
  exact Ideal.unit_mul_mem_iff_mem _ (isUnit_tag q hq)

end

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "L" => Laurent p (unitBall K)
local notation "k" => Laurent p (resField K)

lemma integral_small_iff (x : Frame p K) :
    (∃ s > 0, ∃ a : WittVector p (unitBall K),
        x - algebraMap _ _ a ∈ ideal p K s) ↔
      ∃ y, Laurent.of y = red p K x := by
  rw [← Laurent.fil_zero_iff]
  constructor
  · rintro ⟨s,hs,a,ha⟩
    exact red_fil hs (mem_fil.mpr ⟨_, Laurent.fil_of a, ha⟩)
  · intro h
    obtain ⟨s,hs,hx⟩ := fil_small_of_red h
    obtain ⟨b,hb,he⟩ := mem_fil.mp hx
    obtain ⟨a,rfl⟩ := Laurent.fil_zero_iff.mp hb
    exact ⟨s,hs,a,he⟩

lemma isUnit_iff (x : Frame p K) : IsUnit x ↔ red p K x ≠ 0 := by
  refine ⟨fun h => (h.map _).ne_zero, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := red_surjective p K (red p K x)⁻¹
  have hxy : red p K (x*y) = 1 := by rw [map_mul, hy, mul_inv_cancel₀ hx]
  obtain ⟨s,hs,a,ha⟩ := (integral_small_iff (x*y)).mpr ⟨1, by rw [hxy, map_one]⟩
  suffices IsUnit (x*y) from isUnit_of_mul_isUnit_left this
  apply isUnit_of_sub_mem hs ha
  apply IsUnit.map
  rw [WittVector.isUnit_iff_coeff_zero]
  have h := red_eq_zero hs ha
  rw [map_sub, hxy, sub_eq_zero, algebraMap_eq, red_of, Laurent.map_of,
    ← map_one Laurent.of] at h
  have h' := Laurent.of_injective h
  have hc : unitBall.residue K (a.coeff 0) = 1 := by
    simpa using congrArg (fun w => WittVector.coeff w 0) h'.symm
  rw [unitBall.isUnit_iff]
  apply le_antisymm (a.coeff 0).2
  by_contra! hn
  rw [← unitBall.residue_eq_zero, hc] at hn
  exact one_ne_zero hn

instance : IsLocalRing (Frame p K) where
  isUnit_or_isUnit_of_add_one := by
    intro a b h
    rw [isUnit_iff, isUnit_iff]
    by_contra! hn
    apply one_ne_zero (α := k)
    rw [← map_one (red p K), ← h, map_add, hn.1, hn.2, add_zero]

end
end OAI.NumberTheory.Langlands.Witt.Frame
