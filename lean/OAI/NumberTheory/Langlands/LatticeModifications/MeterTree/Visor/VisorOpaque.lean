module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor
import OAI.ArithmeticGeometry.Langlands.CyclicWeightValuation
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Saturation for two prices

A column divisible into a lattice by both p and a bracket is already inside.
Use projectivity on ghost coordinates where the lattice is finite projective,
then descend via Laurent.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor

open ArithmeticGeometry.Langlands

private lemma squeeze_aux {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (X : Submodule R V) (hproj : FiniteProjective R X)
    {a b : R} (hp : Prime a) (hn : ¬ a ∣ b) (ha : Function.Injective (a • · : V → V))
    (x : V) (hx : a • x ∈ X) (hb : b • x ∈ X) : x ∈ X := by
  obtain ⟨_, _⟩ := hproj
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R X
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  let u : X := ⟨_, hx⟩
  let v : X := ⟨_, hb⟩
  have h : b • g u = a • g v := by
    rw [← map_smul, ← map_smul]
    exact congrArg _ (Subtype.ext (smul_comm ..))
  have (i : Fin n) : a ∣ g u i :=
    (hp.dvd_or_dvd (show a ∣ b * g u i from ⟨g v i, congrFun h i⟩)).resolve_left hn
  choose z hz using this
  have hu : u = a • f z := by
    rw [← map_smul, ← show g u = a • z from funext hz, ← LinearMap.comp_apply, hg]
    rfl
  rw [show x = (f z).val from ha (congrArg Subtype.val hu)]
  exact Subtype.property _

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "O" => unitBall (Tilt p (Cp p))
local notation "A" => AinfC p

lemma squeeze (e : Fin n ≃ ι) (k : ℤ) (Y : Fr p ι) (X : Lat p n O)
    (v : ι → FrameC p) (q : ℚ) (hx : (p:ℚ) • v ∈ visible e k Y X)
    (hb : boxBracket p q • v ∈ visible e k Y X) : v ∈ visible e k Y X := by
  obtain ⟨x, hx, h⟩ := hx
  obtain ⟨x, rfl⟩ := p_shift.surjective x
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at h
  obtain rfl := smul_right_injective _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h
  let a := (p:ℚ)^(-k)*q
  have hq : boxPhi p k (boxBracket p a) = boxBracket p q := by
    rw [boxPhi_boxBracket, show (p:ℚ)^k * a = q from ?_]
    dsimp [a]
    rw [zpow_neg, mul_inv_cancel_left₀]
    exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have he : beam e k Y (boxBracket p a • x) = boxBracket p q • beam e k Y x := by
    rw [← hq]; exact LinearMap.map_smulₛₗ ..
  obtain ⟨z, hz, h⟩ := hb
  obtain rfl := beam_inj e k Y (h.trans he.symm)
  refine ⟨x, ?_, rfl⟩
  refine squeeze_aux X.sub X.rank.toFiniteProjective (boxP_prime p)
    (boxP_not_dvd_boxBracket p a) ?_ (shade x) ?_ ?_
  · intro x y h
    apply (Lat.scale 1).injective
    rw [Lat.scale_one, Lat.scale_one]; exact h
  · rw [← map_smul, Nat.cast_smul_eq_nsmul]; exact hx
  · rw [← map_smul]; exact hz

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor
