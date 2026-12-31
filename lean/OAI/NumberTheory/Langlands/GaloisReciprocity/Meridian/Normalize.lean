module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian.Field
public import OAI.NumberTheory.Langlands.AdeleLevel
import OAI.NumberTheory.Langlands.AdeleModulus
import OAI.NumberTheory.Langlands.AdeleDiscrete
import OAI.NumberTheory.Langlands.Place.OfEmb
import OAI.NumberTheory.Langlands.Place.Map
import OAI.NumberTheory.Langlands.PadicLocalField

/-!
# Gaussian idele normalization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian

attribute [local instance] prime5

open _root_.NumberField Filter Topology

/-- Smooth negative-projection multiplying ideles onto the unit stage. -/
structure Pin (F : Type) [Field F] [NumberField F] where
  pi : Idele F →* Fˣ
  principal (x) : pi (Idele.principal F x) = x⁻¹
  smooth : ∀ᶠ y in 𝓝 1, pi y = 1
  level (x) : x * Idele.principal F (pi x) ∈ Idele.level ∅

variable {F : Type} [Field F] [NumberField F]

lemma Pin.exists_of_subgroup (H : Subgroup (Idele F)) (le : H ≤ Idele.level ∅)
    (op : (H : Set (Idele F)) ∈ 𝓝 1)
    (unit : ∀ x, Idele.principal F x ∈ H → x = 1)
    (cov : ∀ x, ∃ y, x * Idele.principal F y ∈ H) : Nonempty (Pin F) := by
  choose f hf using cov
  have un (x) (y) (h : x * Idele.principal F y ∈ H) : f x = y := by
    apply div_eq_one.mp
    apply unit
    rw [map_div, ← mul_div_mul_left_eq_div _ _ x]
    exact H.div_mem (hf x) h
  have on {x} (h : x ∈ H) : f x = 1 := un _ _ (by simpa)
  refine ⟨⟨⟨⟨f,on H.one_mem⟩,fun x y => un _ _ ?_⟩,
    fun x => un _ _ (by simp),
    eventually_of_mem op fun _ hx => on hx, fun x => le (hf x)⟩⟩
  change x * y * Idele.principal F (f x * f y) ∈ H
  rw [map_mul,mul_mul_mul_comm]
  exact H.mul_mem (hf x) (hf y)

namespace District

variable (D : District F)

private abbrev L (F : Type) [Field F] [NumberField F] := (Idele.level (K := F) ∅)

lemma eval5 : ∃ h : Idele F →ₜ* ℚ_[5],
    (∀ x, h (Idele.principal F x) = D.loc x) ∧
    (∀ x ∈ Idele.level ∅, ‖h x‖ ≤ 1) ∧ (∀ x : 𝓞 F, ‖D.loc x‖ ≤ 1) := by
  obtain ⟨v,ve,_⟩ := Place.ofLocal_finite D.loc
  have e (x) : ‖D.loc x‖ = v.toPlace.abv x := by rw [ve, Place.abv_ofLocal]
  let g := v.toPlace.extend D.loc e
  have hg := v.toPlace.isometry_extend D.loc e

  let h : v.Compˣ →ₜ* ℚ_[5] :=
    ⟨g.toMonoidHom.comp (Units.coeHom _), hg.continuous.comp Units.continuous_val⟩
  refine ⟨h.comp (Idele.eval v.toPlace), ?_, ?_, ?_⟩
  · intro x
    exact v.toPlace.extend_algebraMap ..
  · intro x hx
    change ‖g (x v.toPlace)‖ ≤ 1
    rw [hg.norm_map_of_map_zero (map_zero _)]
    exact ((v.mem_ringUnits _).mp (hx _ (Set.notMem_empty _))).le
  · intro x
    rw [e]; exact v.abv_int_le_one _

def pad : 𝓞 F →+* ℤ_[5] :=
  (D.loc.comp (algebraMap (𝓞 F) F)).codRestrict (PadicInt.subring _)
    D.eval5.choose_spec.2.2

include D

theorem pin
    (cov : ∀ x, ∃ y, x * Idele.principal F y ∈ Idele.level ∅)
    (level : ∀ x, Idele.principal F x ∈ Idele.level ∅ ↔
      x ∈ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range) :
    Nonempty (Pin F) := by
  obtain ⟨h,p,b,_⟩ := D.eval5
  let u : L F →* ℤ_[5] :=
    (h.toMonoidHom.comp (L F).subtype).codRestrict (PadicInt.subring _)
      (fun x => b x x.prop)
  let r := (PadicInt.toZMod.toMonoidHom.comp u).toHomUnits
  let f := PadicInt.toZMod.comp D.pad
  let a := Units.map (algebraMap (𝓞 F) F).toMonoidHom
  let q (x : (𝓞 F)ˣ) : L F := ⟨Idele.principal F (a x), (level _).mpr ⟨_,rfl⟩⟩
  have eq x : r (q x) = Units.map f.toMonoidHom x :=
    Units.ext (congrArg PadicInt.toZMod (Subtype.ext (p (a x)) : u (q x) = D.pad x))
  refine Pin.exists_of_subgroup (r.ker.map (L F).subtype) ?_ ?_ ?_ ?_
  · rintro _ ⟨x,_,rfl⟩; exact x.prop
  · have c : ∀ᶠ x in 𝓝 1, ‖h x - 1‖ < 1 :=
      (isOpen_lt (h.continuous.sub continuous_const).norm continuous_const).mem_nhds
        (by simp)
    filter_upwards [c,(Idele.isOpen_level ∅).mem_nhds (L F).one_mem] with x hx lx
    refine ⟨⟨x,lx⟩, Units.ext ?_, rfl⟩
    change PadicInt.toZMod (u _) = 1
    rw [← map_one PadicInt.toZMod, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd]
    exact hx
  · rintro x ⟨y,hy,e⟩
    obtain ⟨z,rfl⟩ := (level x).mp (by rw [← e]; exact y.prop)
    have hz : z = 1 := D.injective_unit f (by
      rw [← eq, map_one, ← (Subtype.ext e : y = q z)]
      exact hy)
    rw [hz,map_one]
  · intro x
    obtain ⟨y,hy⟩ := cov x
    let z : L F := ⟨_,hy⟩
    obtain ⟨t,ht⟩ := D.surjective_unit f (r z)⁻¹
    refine ⟨y * a t, z * q t, ?_,?_⟩
    · change r (z * q t) = 1
      rw [map_mul,eq,ht,mul_inv_cancel]
    · rw [map_mul,map_mul,← mul_assoc]
      rfl

end District

lemma Pin.integral (P : Pin F) (x : Idele F)
    (hx : ∀ v : FinPlace F, 1 ≤ ‖(x v.toPlace).val‖) :
    ∃ y : 𝓞 F, y.1 = (P.pi x : F) := by
  refine (mem_ringOfIntegers_iff _).mpr fun v => ?_
  have e := (v.mem_ringUnits _).mp (P.level x v.toPlace (Set.notMem_empty _))
  change ‖(x v.toPlace).val * algebraMap F _ (P.pi x)‖ = 1 at e
  rw [norm_mul,v.toPlace.norm_algebraMap] at e
  nlinarith [hx v]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian
