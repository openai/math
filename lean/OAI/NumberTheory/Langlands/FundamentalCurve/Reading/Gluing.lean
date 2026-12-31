module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterBasic
public import Mathlib.RingTheory.Adjoin.FG
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Access

/-!
# Checking the pricing condition on finitely generated subalgebras
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open Filter Topology

variable {k L B : Type} [Field k] [Ring L] [Algebra k L] [CommRing B] [Algebra k B]

/-- Glue compatible positive functionals given on fg subalgebras. -/
lemma glue (a : ∀ A : Subalgebra k B, A.FG → Trop k A →+o ℝ)
    (h : ∀ (A C : Subalgebra k B) (hle : A ≤ C) (hA hC D),
      a C hC (Trop.map (Subalgebra.inclusion hle) D) = a A hA D) :
    ∃ f : Trop k B →+o ℝ, ∀ (A : Subalgebra k B) hA D, f (Trop.map A.val D) = a A hA D := by
  let up (A C : Subalgebra k B) (hle : A ≤ C) := Trop.map (Subalgebra.inclusion hle)
  have up_val (A C : Subalgebra k B) (hle : A ≤ C) (D) :
      Trop.map C.val (up A C hle D) = Trop.map A.val D :=
    (Trop.map_comp ..).symm
  have both (X Y : Trop k B) : ∃ A : Subalgebra k B, A.FG ∧
      X ∈ Set.range (Trop.map A.val) ∧ Y ∈ Set.range (Trop.map A.val) := by
    obtain ⟨s,hs,hs'⟩ := Trop.finite_supp X
    obtain ⟨t,ht,ht'⟩ := Trop.finite_supp Y
    refine ⟨Algebra.adjoin k (s ∪ t), Subalgebra.fg_def.mpr ⟨_, hs.union ht, rfl⟩,
      hs' _ (fun _ hx => ⟨⟨_, Algebra.subset_adjoin (.inl hx)⟩, rfl⟩),
      ht' _ (fun _ hx => ⟨⟨_, Algebra.subset_adjoin (.inr hx)⟩, rfl⟩)⟩
  have ex (X : Trop k B) : ∃ b, ∀ (A : Subalgebra k B) hA D, Trop.map A.val D = X → b = a A hA D := by
    obtain ⟨C,hC,⟨E,rfl⟩,-⟩ := both X X
    refine ⟨a C hC E, fun A hA D he => ?_⟩
    have eq : up C (A ⊔ C) le_sup_right E = up A (A ⊔ C) le_sup_left D := by
      apply Trop.map_injective (f := (A ⊔ C).val) Subtype.val_injective
      rw [up_val, up_val, he]
    exact (h C _ le_sup_right hC (hA.sup hC) E).symm.trans
      ((congrArg _ eq).trans (h A _ le_sup_left hA (hA.sup hC) D))
  choose f hf using ex
  refine ⟨{ toFun := f, map_add' := ?_, map_zero' := ?_, monotone' := ?_ },
    fun _ hA D => hf _ _ hA D rfl⟩

  · rw [hf 0 ⊥ Subalgebra.fg_bot 0 (map_zero _), map_zero]
  · intro X Y
    obtain ⟨A,hA,⟨D,rfl⟩,⟨E,rfl⟩⟩ := both X Y
    rw [hf _ _ hA (D+E) (map_add ..), hf _ _ hA D rfl, hf _ _ hA E rfl, map_add]
  · intro X Y hle
    obtain ⟨A,hA,⟨D,rfl⟩,⟨E,rfl⟩⟩ := both X Y
    rw [hf _ _ hA D rfl, hf _ _ hA E rfl]
    exact OrderHomClass.monotone _ ((Trop.map_le_map_iff Subtype.val_injective).mp hle)


variable {m : Meter k L} [m.Regular] {r : Reading k L B} {fee : L → ℝ}

lemma compatible {C : Type} [CommRing C] [Algebra k C] (hr : r.OK m)
    (f : C →ₐ[k] B)
    {a b} (ha : (r.comp f).localize.Prices fee a) (hb : r.localize.Prices fee b) (D) :
    comap b r.inc (Trop.map f D) = comap a (r.comp f).inc D := by
  have h := hb.comp (r.mapLocal f)
  rw [localize_comp_mapLocal] at h
  rw [ha.unique h (hr.comp f).manyUnits]
  change b (Trop.map r.inc (Trop.map f D)) =
    b (Trop.map (r.mapLocal f) (Trop.map _ D))
  rw [← Trop.map_comp, ← Trop.map_comp,
    show (r.mapLocal f).comp (r.comp f).inc = r.inc.comp f from AlgHom.ext (mapLocal_inc f)]

public theorem exists_price_of_fg (hr : r.OK m)
    (h : ∀ A : Subalgebra k B, A.FG → ∃ a, (r.comp A.val).localize.Prices fee a) :
    ∃ a, r.Prices fee a := by
  choose a ha using h
  obtain ⟨b,hb⟩ := glue (fun A hA => comap (a A hA) (r.comp A.val).inc)
    (fun A C hle hA hC D =>
      compatible (hr.comp C.val) (Subalgebra.inclusion hle) (ha A hA) (ha C hC) D)
  refine ⟨b, ?_⟩
  intro x hx
  -- Lift x; its image on the localized restriction is a unit.
  let A := Algebra.adjoin k ({x} : Set B)
  have hA : A.FG := Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton _, rfl⟩

  let y : A := ⟨x, Algebra.subset_adjoin rfl⟩
  let s := r.comp A.val
  have hy : IsUnit (s.inc y) := (inc_isUnit_iff _).mpr fun n => hx.map (r.eval n)
  change Tendsto (r.dyadic fee (A.val y)) _ (𝓝 (b (Trop.pair k (A.val y))))
  rw [← Trop.map_pair, hb A hA, ← dyadic_comp]
  change Tendsto (s.dyadic fee y) _ (𝓝 (a A hA (Trop.map s.inc (Trop.pair k y))))
  rw [Trop.map_pair, ← show (s.localize.comp s.inc).dyadic fee y = s.dyadic fee y by
    rw [localize_comp], dyadic_comp]
  exact ha A hA _ hy

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading

