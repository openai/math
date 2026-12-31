module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PartingAPI

import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
import OAI.NumberTheory.Langlands.ZHat.Pow
import OAI.NumberTheory.Langlands.ClosureHom.RangeEquiv
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-!
# Splitting projective obstructions without adding ramification at chosen places

The arithmetic input for the blocks lemma (Paper 8). Use Tate vanishing to split
over a number field of the obstruction, then Grunwald to adjust. Mackey ensures
the adjustment works even when we cut a normal extension of the original base.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

open AbsGal

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-! ## Inertia as a conjugation-stable subset -/

private def band (S : Set (FinPlace K)) : Set (AbsGal K) :=
  {x | ∃ v ∈ S, ∃ τ ∈ inertia v.Comp, ∃ z, v.loc.galMap τ * z = z * x}

private lemma band_conj (S : Set (FinPlace K)) (g x) (hx : x ∈ band S) :
    g * x * g⁻¹ ∈ band S := by
  obtain ⟨v, hv, τ, hτ, z, h⟩ := hx
  refine ⟨v, hv, τ, hτ, z * g⁻¹, ?_⟩
  rw [← mul_assoc, h]
  simp [mul_assoc]

private lemma square (f : ClosureHom K L)
    (v : FinPlace K) (w : FinPlace L) (hw : w.restrict f.base = v) :
    ∃ (b : ClosureHom v.Comp w.Comp) (r : AbsGal K), Continuous b.base ∧
      f.IsLocRep v.loc w.loc b r := by
  have h : w.toPlace.restrict f.base = v.toPlace := congrArg Place.finite hw
  let b := ClosureHom.of (Place.map f.base h)
  obtain ⟨r, hr⟩ := Place.exists_isLocRep f _ _ h b rfl
  exact ⟨b, r, Place.continuous_map _ _, hr⟩

private lemma above (f : ClosureHom K L) (v : FinPlace K) (z : AbsGal K) :
    ∃ w : FinPlace L, w.restrict f.base = v ∧ f.locPlace v.loc z = w.toPlace := by
  have h := (f.restrict_locPlace v.loc z).trans v.toPlace.ofLocal_comp
  generalize f.locPlace v.loc z = a at *
  cases a with
  | infinite => cases h
  | finite w => exact ⟨w, Place.finite.inj h, rfl⟩

-- Elementary transport of intertwining identities
private lemma transport {G : Type} [Group G] {a z x b r y : G}
    (h : a * z = z * x) (he : b * z = r * y) :
    b * a * b⁻¹ * r = r * (y * x * y⁻¹) := by
  apply mul_right_cancel (b := y)
  simp only [mul_assoc, ← he, inv_mul_cancel_left, h, inv_mul_cancel, mul_one]
  rw [← mul_assoc, he, mul_assoc]

private lemma band_pull (f : ClosureHom K L) (S : Set (FinPlace K)) :
    f.galMap ⁻¹' band S = band {w | w.restrict f.base ∈ S} := by
  ext x
  constructor
  · rintro ⟨v, hv, τ, hτ, z, h⟩
    obtain ⟨w, hw, hl⟩ := above f v z
    obtain ⟨b, r, hb, hr⟩ := square f v w hw
    have same := hl.trans ((hr.locPlace hb).trans w.toPlace.ofLocal_comp).symm
    obtain ⟨t, σ, he⟩ := (f.locPlace_eq_iff v.loc v.toPlace.denseRange).mp same
    have action :
        v.loc.galMap (t * τ * t⁻¹) * r = r * f.galMap (σ * x * σ⁻¹) := by
      simp only [map_mul, map_inv]; exact transport h he
    obtain ⟨s, hs, hs'⟩ := hr.stabilizer v.toPlace.denseRange
      w.toPlace.denseRange hb action
    refine ⟨w, show _ ∈ S from hw.symm ▸ hv, s, ?_, σ, by rw [hs', inv_mul_cancel_right]⟩
    apply (b.galMap_mem_inertia hb s).mp
    rw [hs]
    exact Subgroup.Normal.conj_mem inferInstance _ hτ t
  · rintro ⟨w, hw, s, hs, z, h⟩
    obtain ⟨b, r, hb, hr⟩ := square f (w.restrict f.base) w rfl
    refine ⟨_, hw, b.galMap s, (b.galMap_mem_inertia hb s).mpr hs, r * f.galMap z, ?_⟩
    rw [← mul_assoc, hr.comm, mul_assoc, ← map_mul, h, map_mul, mul_assoc]

variable {A : Type} [Group A]

private lemma unram_iff (f : AbsGal K →* A) (S : Finset (FinPlace K)) :
    Unram f S ↔ band (S : Set (FinPlace K)) ⊆ f.ker := by
  refine ⟨?_, fun h v hv τ hτ => h ⟨v, hv, τ, hτ, 1, by simp⟩⟩
  rintro h x ⟨v, hv, τ, hτ, z, eq⟩
  have := congrArg f eq
  rw [map_mul, map_mul, h v hv τ hτ, one_mul] at this
  exact mul_left_cancel (this.symm.trans (mul_one _).symm)

/-! ## Unramified adjustment to Tate splitting -/

variable {k : Type} [NontriviallyNormedField k] [LocalFld k] [IsUltrametricDist k]

open Multiplicative in
private lemma frobenius (z : Multiplicative ZHat) :
    degree k (ZHat.pow (aFrob k) z) = z := by
  have : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
  have h : Continuous (ofAdd : ZHat → _) := continuous_id
  refine ZHat.denseRange_natCast.induction_on (p := fun t =>
    degree k (ZHat.pow (aFrob k) (ofAdd t)) = ofAdd t) z.toAdd
    (isClosed_eq ((degree k).continuous.comp ((ZHat.pow _).continuous.comp h)) h) ?_
  intro n
  rw [ZHat.pow_natCast, map_pow, degree_aFrob]
  exact congrArg ofAdd (show n • (1 : ZHat) = _ from nsmul_one n)

private lemma Solution.extend_inertia {c : A → A → Circle} {f : AbsGal k →* A} {b}
    (h : Solution c f b) (hn : c 1 1 = 1) (lc : IsLocallyConstant b)
    (hu : inertia k ≤ f.ker) :
    ∃ χ : AbsGal k →* Circle, IsLocallyConstant χ ∧ ∀ x ∈ inertia k, χ x = b x := by
  let u := (ZHat.pow (aFrob k)).comp (degree k)
  have compat (x) : f (u x) = f x := by
    apply div_eq_one.mp
    rw [← map_div]
    apply hu
    rw [mem_inertia, map_div, div_eq_one]
    exact frobenius _
  obtain ⟨χ, l, hχ⟩ := h.extend hn lc u.toMonoidHom u.continuous compat
  exact ⟨χ, l, fun x hx => hχ x <| (congrArg (ZHat.pow (aFrob k)) hx).trans (map_one _)⟩

/-- Character approximation input (Grunwald). -/
@[expose] public def Adjust : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (S : Set (FinPlace F)), S.Finite →
    ∀ ψ : (v : S) → AbsGal v.val.Comp →* Circle, (∀ v, IsLocallyConstant (ψ v)) →
      ∃ χ : AbsGal F →* Circle, IsLocallyConstant χ ∧
        ∀ v : S, ∀ g, χ (v.val.loc.galMap g) = ψ v g

private lemma Solution.adjust (ad : Adjust) {c : A → A → Circle} {f : AbsGal K →* A} {b}
    (h : Solution c f b) (hc : Law c) (hn : c 1 1 = 1) (lc : IsLocallyConstant b)
    {S : Set (FinPlace K)} (hS : S.Finite) (hu : band S ⊆ f.ker) :
    ∃ b', Solution c f b' ∧ IsLocallyConstant b' ∧ ∀ x ∈ band S, b' x = 1 := by
  have triv (v : S) (x) (hx : x ∈ inertia v.val.Comp) :
      f (v.val.loc.galMap x) = 1 := hu ⟨v, v.2, x, hx, 1, by simp⟩
  have perPlace (v : S) := (h.comp v.val.loc.galMap.toMonoidHom
    (f.comp v.val.loc.galMap.toMonoidHom) (fun _ => rfl)).extend_inertia hn
      (lc.comp_continuous v.val.loc.galMap.continuous) (fun x => triv v x)
  choose ψ hψ eqn using perPlace
  obtain ⟨χ, lχ, matchup⟩ := ad K S hS ψ hψ
  refine ⟨_, h.twist χ, lc.div lχ, ?_⟩
  rintro x ⟨v, hv, τ, hτ, z, e⟩
  have eqx : x = z⁻¹ * v.loc.galMap τ * (z⁻¹)⁻¹ := by
    rw [inv_inv, mul_assoc, e, inv_mul_cancel_left]
  rw [eqx, (h.twist χ).conj hc hn _ _ (triv ⟨v, hv⟩ τ hτ)]
  exact div_eq_one.mpr ((matchup ⟨v, hv⟩ τ).trans (eqn ⟨v, hv⟩ τ hτ)).symm

/-- Tate vanishing (special case circle). -/
@[expose] public def Nullity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (c : AbsGal F → AbsGal F → Circle),
    IsLocallyConstant (Function.uncurry c) → Law c →
      ∃ b, IsLocallyConstant b ∧ Solution c (.id _) b

variable [TopologicalSpace A] [DiscreteTopology A]

private lemma on_field (nul : Nullity) (ad : Adjust)
    {S : Set (FinPlace K)} (hS : S.Finite) (d : Mini A)
    (f : AbsGal K →* A) (hf : Continuous f) (hu : band S ⊆ f.ker) :
    ∃ b, Solution d.1 f b ∧ IsLocallyConstant b ∧ ∀ x ∈ band S, b x = 1 := by
  obtain ⟨b, lc, hb⟩ := nul K (fun x y => d.1 (f x) (f y))
    ((show IsLocallyConstant (Function.uncurry d.1) from fun _ =>
      isOpen_discrete _).comp_continuous (hf.prodMap hf))
    (fun x y z => by simpa only [map_mul] using d.2.1 (f x) (f y) (f z))
  exact (show Solution d.1 f b from hb).adjust ad d.2.1 d.2.2.1 lc hS hu

private lemma on_subgroup (nul : Nullity) (ad : Adjust)
    {S : Set (FinPlace K)} (hS : S.Finite) (d : Mini A)
    (H : Subgroup (AbsGal K)) (ho : IsOpen (H : Set (AbsGal K)))
    (f : H →* A) (hf : Continuous f)
    (hu : ∀ x : H, (x : AbsGal K) ∈ band S → f x = 1) :
    ∃ b, Solution d.1 f b ∧ IsLocallyConstant b ∧
      ∀ x : H, (x : AbsGal K) ∈ band S → b x = 1 := by
  obtain ⟨L, _, ρ, hρ, he⟩ := ClosureHom.exists_range ⟨H, ho⟩
  change ρ.range = H at he
  subst H
  have : NumberField L :=
    letI := ρ.base.toAlgebra
    haveI : Module.Finite K L := hρ
    NumberField.of_module_finite K L
  let e : AbsGal L ≃ₜ* ρ.range := ρ.openRangeEquiv hρ
  have finite : {w : FinPlace L | w.restrict ρ.base ∈ S}.Finite :=
    hS.preimage' (f := fun w => FinPlace.restrict w ρ.base)
      fun v _ => FinPlace.finite_fiber ρ.base v
  have eqn (x) : x ∈ band {w | w.restrict ρ.base ∈ S} ↔ (e x : AbsGal K) ∈ band S := by
    rw [← band_pull]; rfl
  obtain ⟨b, hb, lc, h0⟩ := on_field nul ad finite d
    (f.comp e.toMulEquiv.toMonoidHom) (hf.comp e.continuous)
    (fun x hx => hu (e x) ((eqn x).mp hx))
  refine ⟨b ∘ e.symm, hb.comp e.symm.toMulEquiv.toMonoidHom _
    (fun x => congrArg f (e.apply_symm_apply x)), lc.comp_continuous e.symm.continuous, ?_⟩
  intro x hx
  exact h0 (e.symm x) (by rwa [eqn, e.apply_symm_apply])

public theorem result (nul : Nullity) (ad : Adjust) : PartingAPI := by
  constructor
  intro F _ _ A _ _ _ _ f hf S hu
  have sub := (unram_iff f S).mp hu
  have pack := simultaneous f hf (band (S : Set (FinPlace F))) (band_conj _) sub
    (fun R d => on_subgroup nul ad S.finite_toSet d (R.comap f)
      ((isOpen_discrete (R : Set A)).preimage hf) (restrict R f)
      ((hf.comp continuous_subtype_val).subtype_mk _)
      (fun _ hx => Subtype.ext (sub hx)))
  obtain ⟨B, _, _, _, _, p, i, hp, sp, eq, unr, split⟩ := pack
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    p, i, hp, sp, eq, (unram_iff _ _).mpr unr, split⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
