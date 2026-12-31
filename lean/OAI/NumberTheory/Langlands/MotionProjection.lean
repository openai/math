module

public import OAI.NumberTheory.Langlands.LocalArcExists
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
import OAI.NumberTheory.Langlands.LocalWeil.Topology
import OAI.NumberTheory.Langlands.MotionArc.ArcProperties
import OAI.NumberTheory.Langlands.ClosureHom.Abs

/-!
# Projection of stabilizers

The map from a stabilizer to the local absolute Galois group is canonical
given a prolongation. We package a hypothesis saying its graph with time
is the image of local Weil; hence at finite places we have a canonical
projection to local Weil.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.Topology _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}

section Gal
variable {v : Place F} {w : Place E}

namespace Prolong
variable (P : Prolong K ι v)

/-- Projection to the local absolute Galois group. -/
def toGal : P.D →ₜ* AbsGal v.Comp :=
  ContinuousMonoidHom.liftAlong P.loc.galMap ((ZF.gal K ι).comp P.D.subtypeₜ)
    ((P.loc.galMap.continuous.isClosedEmbedding P.galMap_loc_injective).isEmbedding)
    (by
      rintro _ ⟨z, rfl⟩
      change ZF.gal K ι z ∈ Set.range P.loc.galMap
      rw [P.loc.mem_range_galMap_iff_norm P.denseRange_loc]
      intro x
      obtain ⟨r, rfl⟩ := (ι.bijective_bar ι.finite).surjective x
      have e : ZF.subtype K ι z • P.pt = P.pt := z.2
      have h := P.pt.abv_smul (ZF.subtype K ι z) r
      rwa [e, P.abv, P.abv, ← ZF.galMap_gal, ι.bar_galMap] at h)

@[simp] theorem galMap_toGal (z) : P.loc.galMap (P.toGal z) = ZF.gal K ι z := by
  erw [toGal, ContinuousMonoidHom.liftAlong_apply]; rfl

/-- Time on the stabilizer. -/
@[expose] def time : P.D →ₜ* Multiplicative ℝ :=
  (ContinuousMonoidHom.fst ..).comp P.D.subtypeₜ

theorem time_apply (z) : P.time z = (z : ZF K ι).1 := rfl

theorem time_isProperMap : IsProperMap P.time :=
  isProperMap_fst_of_compactSpace.comp
    P.D.isClosed'.isClosedEmbedding_subtypeVal.isProperMap

end Prolong

namespace LocalArc

variable {P : Prolong K ι v} {Q : Prolong K ι' w} (b : LocalArc P Q)

theorem gal_square (σ) :
    P.loc.galMap (b.g.galMap σ) = b.a.f.galMap (Q.loc.galMap σ) := by
  rw [← ClosureHom.comp_galMap_apply, ← ClosureHom.comp_galMap_apply, b.square]

theorem toGal_map (z) : P.toGal (b.map z) = b.g.galMap (Q.toGal z) := by
  apply P.galMap_loc_injective
  rw [b.gal_square, P.galMap_toGal, b.coe_map, b.a.gal_map, Q.galMap_toGal]

theorem mem_range_map_iff_toGal (z) :
    z ∈ Set.range b.map ↔ P.toGal z ∈ Set.range b.g.galMap := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (b.toGal_map y).symm⟩
  · rintro ⟨σ, hσ⟩
    rw [b.mem_range_map, b.a.mem_range_map, ← P.galMap_toGal, ← hσ]
    exact ⟨_, (b.gal_square σ).symm⟩

end LocalArc
end Gal

open Langlands.LocalWeil

variable (K) in
/-- Projection of each stabilizer is exactly the image of local Weil. -/
class StabProjection : Prop where
  range_eq {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {v : Place F}
    (P : Prolong K ι v) :
    Set.range (P.toGal.prod P.time) =
      Set.range ((toGalois v.Comp).prod (ntime v.Comp))

lemma LocalWeil.exists_toGalois_ntime_arch
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsArch L]
    (σ : AbsGal L) (t : Multiplicative ℝ) :
    ∃ w, toGalois _ w = σ ∧ ntime _ w = t := by
  obtain ⟨w, rfl⟩ := surjective_toGalois_arch L σ
  let s := (t.toAdd - (ntime L w).toAdd) / 2
  let z : ℂˣ := Units.mk0 (Real.exp s : ℂ) (by simp)
  refine ⟨ofComplex L z * w, by simp, Multiplicative.toAdd.injective ?_⟩
  rw [map_mul, toAdd_mul, ntime_ofComplex,
    show (z : ℂ) = Real.exp s from rfl,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le, Real.log_exp]
  dsimp [s]
  ring

variable [StabProjection K]

namespace Prolong

section
variable {v : Place F} (P : Prolong K ι v)

theorem exists_toGal_time (w : LocalWeil v.Comp) :
    ∃ z, P.toGal z = toGalois _ w ∧ P.time z = ntime _ w := by
  obtain ⟨z, h⟩ := (StabProjection.range_eq P).ge (Set.mem_range_self w)
  exact ⟨z, congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem denseRange_toGal : DenseRange P.toGal := by
  refine (denseRange_toGalois v.Comp).mono ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨z, hz, -⟩ := P.exists_toGal_time w
  exact ⟨z, hz⟩

end

variable {v : FinPlace F} (P : Prolong K ι v)

/-- Projection to local Weil at a finite place. -/
def toWeil : P.D →ₜ* LocalWeil v.Comp :=
  ((toGalois v.Comp).prod (ntime v.Comp)).liftAlong (P.toGal.prod P.time)
    (isClosedEmbedding_toGalois_ntime v.Comp).isEmbedding (StabProjection.range_eq P).le

private lemma prod_toWeil (z) :
    (toGalois _ (P.toWeil z), ntime _ (P.toWeil z)) = (P.toGal z, P.time z) := by
  change ((toGalois v.Comp).prod (ntime v.Comp)) (P.toWeil z) = _
  erw [toWeil, ContinuousMonoidHom.liftAlong_apply]
  rfl

@[simp] theorem toGalois_toWeil (z) : toGalois _ (P.toWeil z) = P.toGal z :=
  congrArg Prod.fst (P.prod_toWeil z)

@[simp] theorem ntime_toWeil (z) : ntime _ (P.toWeil z) = P.time z :=
  congrArg Prod.snd (P.prod_toWeil z)

theorem toWeil_eq_iff (z w) :
    P.toWeil z = w ↔ ZF.gal K ι z = P.loc.galMap (toGalois _ w) := by
  rw [← P.galMap_toGal, P.galMap_loc_injective.eq_iff,
    ← P.toGalois_toWeil, (injective_toGalois _).eq_iff]

theorem toWeil_surjective : Function.Surjective P.toWeil := by
  intro w
  obtain ⟨z, hz, -⟩ := P.exists_toGal_time w
  exact ⟨z, injective_toGalois _ ((P.toGalois_toWeil z).trans hz)⟩

theorem toWeil_isProperMap : IsProperMap P.toWeil := by
  apply isProperMap_of_comp_of_t2 (map_continuous P.toWeil) (map_continuous (ntime v.Comp))
  rw [show ntime v.Comp ∘ P.toWeil = P.time from funext P.ntime_toWeil]
  exact P.time_isProperMap

theorem toWeil_isQuotientMap : IsQuotientMap P.toWeil :=
  P.toWeil_isProperMap.isClosedMap.isQuotientMap P.toWeil.continuous P.toWeil_surjective

end Prolong

namespace LocalArc

variable {v : FinPlace F} {w : FinPlace E}
  {P : Prolong K ι v} {Q : Prolong K ι' w} (b : LocalArc P Q)

theorem toWeil_map (z) :
    P.toWeil (b.map z) = LocalWeil.map b.g b.continuous (Q.toWeil z) := by
  apply injective_toGalois _
  simp [toGalois_map, b.toGal_map]

theorem mem_range_map_iff_toWeil (z) :
    z ∈ Set.range b.map ↔ P.toWeil z ∈ Set.range (LocalWeil.map b.g b.continuous) := by
  change _ ↔ _ ∈ (LocalWeil.map b.g b.continuous).toMonoidHom.range
  rw [b.mem_range_map_iff_toGal, LocalWeil.range_map, ← P.toGalois_toWeil]
  rfl

end LocalArc

lemma Prolong.exists_toGal_time_inf {v : InfinitePlace F} (P : Prolong K ι v)
    (σ : AbsGal v.Comp) (t) : ∃ z, P.toGal z = σ ∧ P.time z = t := by
  obtain ⟨w, rfl, rfl⟩ := exists_toGalois_ntime_arch σ t
  exact P.exists_toGal_time w

end OAI.NumberTheory.Langlands
