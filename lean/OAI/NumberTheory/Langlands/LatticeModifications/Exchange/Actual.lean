module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ActualAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Probe
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Nonassoc
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Corner
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Actual exchange square

Choose a pivot by valuation in the untilt. This produces a valid
square when the tags are separated. Thus one can swap the edges,
and the corner result gives uniqueness.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

variable {n : ℕ} {E : Type}

lemma normalize {A K : Type} [CommRing A] [NormedField K] [IsUltrametricDist K]
    (f : A →+* unitBall K) (hf : Function.Surjective f) (o : Fin n)
    (v : Fin n → unitBall K) :
    ∃ w : Fin n → A, (∃ j, w j = 1) ∧ ∃ δ, ∀ i, v i = δ * f (w i) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
    ⟨o, Finset.mem_univ _⟩
  have h (i) : ∃ a, v i = v j * f a := by
    obtain ⟨x, hx⟩ := unitBall.dvd_iff_norm_le.mpr (hj i (Finset.mem_univ _))
    obtain ⟨a, rfl⟩ := hf x
    exact ⟨a, hx⟩
  choose w hw using h
  refine ⟨Function.update w j 1, ⟨j, Function.update_self ..⟩, v j, fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    simp
  · rw [Function.update_of_ne hi]
    exact hw i

variable {p : ℕ} {K : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

open Tags _root_.OAI.NumberTheory.Langlands.Witt

local notation "A" => WittVector p (unitBall K)
local notation "R" => Frame p K
local notation "ι" => algebraMap A R

variable {t : unitBall K} {γ α : Tag p K}
variable {x y : Step n E}

lemma reg (γ : Tag p K) : IsRegular γ.α := by
  rw [Commute.isRegular_iff (fun _ => mul_comm _ _)]
  intro a b h
  exact Frame.algebraMap_injective <| γ.unit.mul_right_inj.mp <| by
    rw [← map_mul, ← map_mul]
    exact congrArg ι h

section
variable [CompleteSpace K]
open Untilt

lemma Separates.pairReg (h : Separates γ α t) : PairReg γ.α α.α := by
  refine ⟨reg γ, reg α, fun {a} ha => ?_⟩
  rw [← eval_eq_zero α.primitive, map_mul] at ha
  rw [← eval_eq_zero α.primitive]
  exact (mul_eq_zero.mp ha).resolve_left h.symm.eval_ne

lemma Separates.half (h : Separates γ α t) (x : Step n E) (hy : y.rank = 1) (g) :
    ∃ a, Half x y γ.α α.α g a := by
  let f := eval α.primitive
  obtain ⟨v, ⟨j, hj⟩, δ, hd⟩ :=
    normalize f (eval_surjective _) y.zeroIdx (fun i =>
      probe y (Gauge.map f g) i * drip x y (f γ.α) i)
  obtain ⟨a, ha, -⟩ := probe_exists y j v hj
  refine ⟨a, (half_iff hy f (eval_eq_zero _) (isRegular_iff_ne_zero.mpr h.symm.eval_ne)).mpr
    (Seen.clear (δ := δ) (fun i => ?_))⟩
  rw [probe_map y a, ha]; exact hd i

lemma Separates.valid (h : Separates γ α t) (hx : x.rank = 1) (hy : y.rank = 1) (g) :
    ∃ a b c, (Square.mk g a b c).Valid x y γ.α α.α := by
  obtain ⟨a, ha⟩ := h.half x hy g
  obtain ⟨c, hc⟩ := h.symm.half (y := x.rev) y.rev hx g⁻¹
  obtain ⟨b, hb⟩ := complete_half h.pairReg (c := c⁻¹) ha (by rwa [inv_inv])
  exact ⟨a, b, c⁻¹, hb⟩

omit [CompleteSpace K] in
lemma back {X Y : Coset n E A R} {z} (h : x.Modifies z X Y) :
    x.rev.Modifies z Y X := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨_, rfl, by rw [Step.diag_rev, mul_inv_cancel_right]⟩

lemma Separates.exchange (h : Separates γ α t) (hx : x.rank = 1) (hy : y.rank = 1)
    {X Y Z : Coset n E A R} (hX : x.Modifies γ.z X Y) (hY : y.Modifies α.z Y Z) :
    ∃! Y', y.Modifies α.z X Y' ∧ x.Modifies γ.z Y' Z := by
  apply existsUnique_of_exists_of_unique
  case hunique =>
    rintro Y₁ Y₂ ⟨ha, hb⟩ ⟨ha', hb'⟩
    exact h.corner_eq hb (back ha) hb' (back ha')
  obtain ⟨r, rfl, rfl⟩ := hX
  obtain ⟨g, rfl⟩ := (Step.modifies_mk ..).mp hY
  obtain ⟨a, b, c, hd⟩ := h.valid hx hy g
  have e : x.diag γ.z * Gauge.map ι g * y.diag α.z =
      Gauge.map ι a * y.diag α.z * Gauge.map ι b * x.diag γ.z * Gauge.map ι c :=
    (Square.valid_unit_iff (d := (Square.mk g a b c).map ι) (u := γ.z)
      (v := α.z)).mp (hd.map ι)
  refine ⟨_, (Step.modifies_mk ..).mpr ⟨a, rfl⟩, (Step.modifies_mk ..).mpr ⟨b, ?_⟩⟩
  rw [mul_assoc (r * x.diag _), mul_assoc r (x.diag _), ← mul_assoc (x.diag _), e]
  simp only [← mul_assoc]
  exact (Coset.mk_mul_map _ _).symm

end

public theorem actualKit : ActualKit where
  corner h _ _ _ _ _ _ _ _ a b c d _ hs := h.corner a b c d hs
  corner_eq h _ _ _ _ _ _ a b c d := h.corner_eq a b c d
  square h _ _ _ a b := h.valid a b
  exchange h _ _ _ a b _ _ _ hX hY := h.exchange a b hX hY

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
