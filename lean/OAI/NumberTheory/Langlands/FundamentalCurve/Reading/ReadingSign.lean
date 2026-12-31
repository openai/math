module

public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.NumberTheory.Langlands.LocalFieldDegree
import OAI.NumberTheory.Langlands.Place.Approximation
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import OAI.NumberTheory.Langlands.LocalFieldFinite
import OAI.NumberTheory.Langlands.InertiaIndex
import OAI.NumberTheory.Langlands.ClosureHom.Factor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A sign to isolate finite-place atoms

Weak approximation, with ramification at `v` (even dyadic) and
split at all other places of the same rational prime.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open Filter Topology IntermediateField

section
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private lemma moves {u : K} (hu : IsUnif u) (r : AlgClosure K)
    (hr : r^2 = algebraMap K _ u) :
    ∃ σ ∈ AbsGal.inertia K, σ r ≠ r := by
  by_contra! hh
  let L := K⟮r⟯
  have : FiniteDimensional K L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hfix : L ≤ fixedField (AbsGal.inertia K) :=
    adjoin_simple_le_iff.mpr ((mem_fixedField_iff ..).mpr hh)
  let f := ClosureHom.ofEmb (algebraMap K L) L.val.toRingHom (fun _ => rfl)
  have hf : f.base.Finite := by
    change (algebraMap K L).Finite
    simpa
  have hi : ramIndex K L = 1 := by
    apply (f.inertia_le_range (isometry_algebraMap K L).continuous).mp
    intro σ hσ
    rw [f.mem_range_iff hf]
    unfold f
    erw [ClosureHom.ofEmb_emb]
    intro x
    exact (mem_fixedField_iff ..).mp (hfix x.prop) σ hσ
  let x : L := ⟨r, mem_adjoin_simple_self K r⟩
  have hx : IsUnif (x * x) := by
    have e : x * x = algebraMap K L u := Subtype.ext (by simpa [x, sq] using hr)
    rw [e, IsUnif, ord_algebraMap, hi, hu.ord_eq, one_smul]
  have h0 := (mul_ne_zero_iff.mp hx.ne_zero).1
  have := hx.ordInt_eq
  rw [ordInt_mul h0 h0] at this
  omega

omit [IsUltrametricDist K] in
private lemma square : ∀ᶠ x in 𝓝 (1 : K), ∃ y, y^2 = x := by
  have h : HasStrictDerivAt (fun y => y^2) 2 (1 : K) := by
    have h := hasStrictDerivAt_id (1 : K)
    simpa [sq, one_add_one_eq_two] using h.fun_mul h
  have e := h.map_nhds_eq (by norm_num)
  rw [one_pow] at e
  rw [← e, eventually_map]
  exact Eventually.of_forall fun y => ⟨y, rfl⟩
end

variable {F : Type} [Field F] [NumberField F] (v : FinPlace F)

private lemma approximation : ∃ u : F,
    IsUnif (algebraMap F v.Comp u) ∧
    ∀ w : FinPlace F, w.p = v.p → w ≠ v → ∃ y : w.Comp, y^2 = algebraMap F w.Comp u := by
  classical
  let I := FinPlace.placesOver F v.p
  let x (i : I) : i.val.Comp := if i.val = v then uniformizer i.val.Comp else (1 : i.val.Comp)
  have he : ∀ᶠ z in 𝓝 x, ∀ i : I,
      (i.val = v → IsUnif (z i)) ∧ (i.val ≠ v → ∃ y : i.val.Comp, y^2 = z i) := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (· i) (𝓝 x) (𝓝 (x i)) := (continuous_apply i).continuousAt
    refine ht.eventually
      (p := fun c => (i.val = v → IsUnif c) ∧ (i.val ≠ v → ∃ y : i.val.Comp, y^2 = c)) ?_
    by_cases hi : i.val = v
    · rw [show x i = (uniformizer i.val.Comp : i.val.Comp) from ite_eq_left hi]
      filter_upwards [eventually_ord_eq (uniformizer i.val.Comp).ne_zero] with c ec
      exact ⟨fun _ => ec.trans (ord_uniformizer _), fun h => (h hi).elim⟩
    · rw [show x i = 1 from ite_eq_right hi]
      filter_upwards [square] with c hc
      exact ⟨fun h => (hi h).elim, fun _ => hc⟩
  have d := Place.denseRange_pi (fun i : I => i.val.toPlace)
    (fun _ _ e => Subtype.ext (Place.finite_inj.mp e))
  obtain ⟨_, h, u, rfl⟩ := mem_closure_iff_nhds.mp (d x) _ he
  exact ⟨u, (h ⟨v, by simp [I]⟩).1 rfl, fun w hw => (h ⟨w, by simp [I, hw]⟩).2⟩

omit [NumberField F] in
private lemma signAux {u : F} {r : AlgClosure F} (hr : r^2 = algebraMap F _ u) :
    ∃ χ : AbsGal F →ₜ* ℂ, (∀ σ, χ σ = 1 ∨ χ σ = -1) ∧ ∀ σ, χ σ = 1 ↔ σ r = r := by
  classical
  have hneg (σ : AbsGal F) (h : σ r ≠ r) : σ r = -r :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hr, σ.commutes])).resolve_left h
  let f (σ : AbsGal F) : ℂ := if σ r = r then 1 else -1
  have hm (σ τ) : f (σ * τ) = f σ * f τ := by
    by_cases h : τ r = r
    · simp [f, h]
    by_cases k : σ r = r
    · have hk : σ (τ r) ≠ r := fun he => h <| σ.injective (he.trans k.symm)
      simp [f, hk, h, k]
    · have hk : σ (τ r) = r := by rw [hneg _ h, map_neg, hneg _ k, neg_neg]
      simp [f, hk, h, k]
  have hc : Continuous f := by
    have ho : IsClopen {σ : AbsGal F | σ r = r} :=
      let S : OpenSubgroup (AbsGal F) := ⟨_, stabilizer_isOpen_of_isIntegral r⟩
      ⟨S.isClosed, S.isOpen'⟩
    exact Continuous.if (by simp [ho.frontier_eq]) continuous_const continuous_const
  refine ⟨{ toFun := f, map_one' := by simp [f], map_mul' := hm, continuous_toFun := hc },
    fun σ => ?_, fun σ => ?_⟩
  · change f σ = _ ∨ f σ = _
    unfold f; split <;> simp
  · change f σ = _ ↔ _
    unfold f; split <;> norm_num <;> assumption

/-- Quadratic, ramified at `v`, split at the other places above `v.p`. -/
structure IsSign (χ : AbsGal F →ₜ* ℂ) : Prop where
  values (σ) : χ σ = 1 ∨ χ σ = -1
  ram (i : ClosureHom F v.Comp) : i.base = algebraMap _ _ →
    ∃ σ ∈ AbsGal.inertia v.Comp, χ (i.galMap σ) ≠ 1
  split (w : FinPlace F) (i : ClosureHom F w.Comp) :
    w.p = v.p → w ≠ v → i.base = algebraMap _ _ → ∀ σ, χ (i.galMap σ) = 1

lemma exists_sign : ∃ χ, IsSign v χ := by
  obtain ⟨u, hu, ho⟩ := approximation v
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgClosure F) u)
    (by decide : 0 < 2)
  obtain ⟨χ, hv, he⟩ := signAux hr
  refine ⟨χ, hv, fun i hi => ?_, fun w i hp hn hi σ => ?_⟩
  · obtain ⟨σ, hσ, hf⟩ := moves hu (i.bar r)
      (by rw [← map_pow, hr, i.commutes, hi])
    exact ⟨σ, hσ, fun h => hf (by rw [← i.bar_galMap, (he _).mp h])⟩
  · obtain ⟨y, hy⟩ := ho w hp hn
    apply (he _).mpr
    apply i.bar.injective
    rw [i.bar_galMap]
    have ee : i.bar r ^ 2 = algebraMap w.Comp _ y ^ 2 := by
      rw [← map_pow, hr, i.commutes, hi, ← map_pow, hy]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ee with e|e <;> simp [e, σ.commutes]

/-- A sign determined by `v` alone. -/
def sign : AbsGal F →ₜ* ℂ := (exists_sign v).choose

lemma isSign_sign : IsSign v (sign v) := (exists_sign v).choose_spec

lemma sign_cases (σ) : sign v σ = 1 ∨ sign v σ = -1 :=
  (isSign_sign v).values _

lemma finite_sign : (Set.range (sign v)).Finite :=
  Set.Finite.subset (Set.toFinite ({1, -1} : Finset ℂ)) (by
    rintro _ ⟨σ, rfl⟩
    simpa using sign_cases v σ)

lemma open_sign : IsOpen {σ | sign v σ = 1} := by
  convert (isOpen_compl_singleton (X := ℂ) (x := -1)).preimage (sign v).continuous using 1
  ext σ
  change sign v σ = 1 ↔ sign v σ ≠ -1
  rcases sign_cases v σ with h|h <;> rw [h] <;> norm_num

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
