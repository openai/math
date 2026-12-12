module

import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois

/-!
# Affine algebra

Define the affine algebra of the curve: weak functions for the stabilizer
of the first basis row, with rational expansion. We show
* finite over ℚ[j], via traces of expansions;
* all complex points are evaluations, via characteristic polynomials.
Normality and the geometric construction follow in later files.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Matrix

variable {N : ℕ} {k l : ℤ} {f g : ℍ → ℂ}

/-! ## Rational forms -/

def topRow (N : ℕ) (γ : SL(2, ℤ)) : Row N := (red N γ).val 0

def mark (N : ℕ) : Row N := ![1,0]

def Lower (N : ℕ) (γ : SL(2, ℤ)) : Prop := topRow N γ 1 = 0

lemma topRow_mul (N : ℕ) (γ δ : SL(2, ℤ)) :
    topRow N (γ * δ) = topRow N γ ᵥ* (red N δ).val := by
  unfold topRow; rw [map_mul]; rfl

lemma topRow_one (N : ℕ) : topRow N 1 = mark N := by
  rw [topRow, map_one]; exact row_ext rfl rfl

/-- Weak form with row invariance and rational coefficients. -/
structure Rational (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  weak : Weak N k f
  fix (γ : SL(2, ℤ)) : topRow N γ = mark N → f ∣[k] γ = f
  rat : Over rats (expansion N f)

lemma Over.neg {R : Subring ℂ} {s : ℂ⸨X⸩} (hs : Over R s) : Over R (-s) :=
  over_iff.mpr (neg_mem (over_iff.mp hs))

lemma Over.C {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) : Over R (HahnSeries.C c) := by
  intro i
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split
  · exact hc
  · exact R.zero_mem

lemma Over.div {s t : ℂ⸨X⸩} (hs : Over rats s) (ht : Over rats t) :
    Over rats (s/t) := by
  rw [rats_iff_auto] at *
  intro σ; rw [map_div₀, hs, ht]

namespace Rational

lemma congr (hf : Rational N k f) {γ δ : SL(2, ℤ)} (h : topRow N γ = topRow N δ) :
    f ∣[k] γ = f ∣[k] δ := by
  have e := hf.fix (γ * δ⁻¹) (by rw [topRow_mul, h, ← topRow_mul, mul_inv_cancel, topRow_one])
  nth_rw 2 [← e]
  rw [← SlashAction.slash_mul, inv_mul_cancel_right]

variable [NeZero N]

lemma zero : Rational N k 0 where
  weak := .zero
  fix γ _ := SlashAction.zero_slash ..
  rat := by rw [HasExpansion.zero.eq, over_iff]; exact zero_mem _

lemma add (hf : Rational N k f) (hg : Rational N k g) : Rational N k (f + g) where
  weak := hf.weak.add hg.weak
  fix γ h := by rw [SlashAction.add_slash, hf.fix γ h, hg.fix γ h]
  rat := by rw [(hf.weak.has.add hg.weak.has).eq]; exact hf.rat.add hg.rat

lemma neg (hf : Rational N k f) : Rational N k (-f) where
  weak := hf.weak.neg
  fix γ h := by rw [SlashAction.neg_slash, hf.fix γ h]
  rat := by rw [hf.weak.has.neg.eq]; exact hf.rat.neg

lemma sub (hf : Rational N k f) (hg : Rational N k g) : Rational N k (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : Rational N k f) (hg : Rational N l g) : Rational N (k+l) (f * g) where
  weak := hf.weak.mul hg.weak
  fix γ h := by rw [mul_slash_SL2, hf.fix γ h, hg.fix γ h]
  rat := by rw [(hf.weak.has.mul hg.weak.has).eq]; exact hf.rat.mul hg.rat

lemma of_level (hf : Weak 1 k f) (hr : Over rats (expansion 1 f)) : Rational N k f :=
  ⟨hf.of_one, fun γ _ => hf.slash_level_one γ, hr.level hf⟩

lemma const {c : ℂ} (hc : c ∈ rats) : Rational N 0 (fun _ => c) :=
  of_level (.const c) (by rw [(HasExpansion.C c).eq]; exact Over.C hc)

lemma one : Rational N 0 1 := const rats.one_mem

lemma pow (hf : Rational N k f) (n : ℕ) : Rational N (k*n) (f ^ n) := by
  induction n with
  | zero => simpa using (one (N := N))
  | succ n ih => simpa [pow_succ, mul_add] using ih.mul hf

lemma div (hf : Rational N k f) (hg : Rational N l g) (hn : ∀ z, g z ≠ 0) :
    Rational N (k-l) (f / g) where
  weak := hf.weak.div hg.weak hn
  fix γ h := by rw [div_slash_SL2, hf.fix γ h, hg.fix γ h]
  rat := by rw [(hf.weak.has.div hg.weak.has).eq]; exact hf.rat.div hg.rat

lemma lower [Weighted] (hf : Rational N k f) {γ : SL(2, ℤ)} (hγ : Lower N γ) :
    Rational N k (f ∣[k] γ) where
  weak := hf.weak.slash γ
  fix δ hδ := by
    rw [← SlashAction.slash_mul]
    apply hf.congr
    rw [topRow_mul]
    change topRow N γ 1 = 0 at hγ
    apply row_ext <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hγ, zero_mul, add_zero]
    · rw [show (red N δ).val 0 0 = 1 from congrFun hδ 0, mul_one]
    · rw [show (red N δ).val 0 1 = 0 from congrFun hδ 1, mul_zero]
  rat := by
    rw [rats_iff_auto]
    intro σ
    let δ := rep (twist (cyc N σ) (red N γ))
    have h : Matches N σ γ δ := (red_rep _).symm
    have e : topRow N δ = topRow N γ := by
      unfold topRow
      rw [← h]
      apply row_ext (twist_a _ _)
      change (red N γ).val 0 1 = 0 at hγ
      rw [twist_b, hγ, zero_mul]
    rw [(hf.weak.conjugates_self hf.rat σ).slash h, hf.congr e]

end Rational

/-! ## The algebra -/

def affineAlgebra (N : ℕ) [NeZero N] : Subalgebra ℚ (ℍ → ℂ) where
  carrier := {f | Rational N 0 f}
  mul_mem' := Rational.mul
  add_mem' := Rational.add
  algebraMap_mem' r := Rational.const (show algebraMap ℚ ℂ r ∈ rats from ⟨r, rfl⟩)

abbrev Aff (N : ℕ) [NeZero N] := ↥(affineAlgebra N)

variable [NeZero N]

lemma rational (f : Aff N) : Rational N 0 f.val := f.property

lemma affine_ext {f g : Aff N} (h : ∀ z, f.val z = g.val z) : f = g :=
  Subtype.ext (funext h)

def ev (N : ℕ) [NeZero N] (z : ℍ) : Aff N →ₐ[ℚ] ℂ :=
  (Pi.evalAlgHom ℚ _ z).comp (affineAlgebra N).val

lemma ev_apply (f : Aff N) (z : ℍ) : ev N z f = f.val z := rfl

lemma unit_of_nonvanishing {f : Aff N} (hf : ∀ z, f.val z ≠ 0) : IsUnit f := by
  rw [isUnit_iff_exists_inv]
  exact ⟨⟨_, Rational.one.div (rational f) hf⟩,
    affine_ext fun z => mul_one_div_cancel (hf z)⟩

def jAff (N : ℕ) [NeZero N] : Aff N := ⟨j, Rational.of_level weakJ (overJ _)⟩

/-! ## Full-level ambient algebra -/

def fullAlgebra (N : ℕ) : Subalgebra ℚ (ℍ → ℂ) where
  carrier := {f | Weak N 0 f}
  mul_mem' := Weak.mul
  add_mem' := Weak.add
  algebraMap_mem' r := Weak.const (algebraMap ℚ ℂ r)

abbrev Full (N : ℕ) := ↥(fullAlgebra N)

namespace Full

omit [NeZero N] in
lemma weak (f : Full N) : Weak N 0 f.val := f.property

def incl (N : ℕ) [NeZero N] : Aff N →ₐ[ℚ] Full N :=
  Subalgebra.inclusion (fun _ h => Rational.weak h)

lemma incl_injective (N : ℕ) [NeZero N] : Function.Injective (incl N) :=
  fun _ _ h => Subtype.ext (congrArg (fun f : Full N => f.val) h)

def series (N : ℕ) [NeZero N] : Full N →ₐ[ℚ] ℂ⸨X⸩ :=
  RingHom.toRatAlgHom {
    toFun f := expansion N f.val
    map_one' := HasExpansion.one.eq
    map_zero' := HasExpansion.zero.eq
    map_mul' f g := ((weak f).has.mul (weak g).has).eq
    map_add' f g := ((weak f).has.add (weak g).has).eq }

lemma series_injective (N : ℕ) [NeZero N] : Function.Injective (series N) :=
  fun f g h => Subtype.ext ((weak f).ext (weak g) h)

def action (α : Deck N) : Full N →ₐ[ℚ] Full N :=
  RingHom.toRatAlgHom {
    toFun f := ⟨_, (weak f).acted α⟩
    map_one' := Subtype.ext (one_slash _)
    map_zero' := Subtype.ext (SlashAction.zero_slash ..)
    map_mul' _ _ := Subtype.ext (act_mul 0 0 _ _ _)
    map_add' _ _ := Subtype.ext (act_add 0 _ _ _) }

def branch (α : Deck N) : Aff N →ₐ[ℚ] Full N := (action α).comp (incl N)

lemma action_branch (α β : Deck N) (f : Aff N) : action β (branch α f) = branch (α * β) f :=
  Subtype.ext ((rational f).weak.act_act _ _)

lemma auto_branch [Weighted] (σ : ℂ ≃+* ℂ) (α : Deck N) (f : Aff N) :
    auto σ (series N (branch α f)) = series N (branch (twist (cyc N σ) α) f) :=
  ((rational f).weak.conjugates_self (rational f).rat σ).rule α

lemma branch_one (f : Aff N) : branch 1 f = incl N f :=
  Subtype.ext (rational f).weak.act_one

end Full

open Polynomial Full

def polyFull (N : ℕ) [NeZero N] : ℚ[X] →ₐ[ℚ] Full N :=
  (incl N).comp (aeval (jAff N))

lemma polyFull_val (p : ℚ[X]) : (polyFull N p).val = aeval j p :=
  ((aeval_algHom_apply ((fullAlgebra N).val.comp (incl N)) (jAff N) p).symm)

lemma invariant_poly {f : Full N} (ha : ∀ α, action α f = f)
    (hr : ∀ σ, auto σ (series N f) = series N f) :
    f ∈ (polyFull N).range := by
  have hw : Weak 1 0 f.val := by
    apply f.weak.level
    intro γ _
    rw [← f.weak.act_red]
    exact congrArg (fun f : Full N => f.val) (ha _)
  obtain ⟨p, hp⟩ := hw.polynomial_j (Over.of_level hw (N := N) (rats_iff_auto.mpr hr))
  exact ⟨p, Subtype.ext ((polyFull_val p).trans hp.symm)⟩

def affSeries (N : ℕ) [NeZero N] : Aff N →ₐ[ℚ] ℂ⸨X⸩ := (series N).comp (incl N)

lemma affSeries_injective (N : ℕ) [NeZero N] : Function.Injective (affSeries N) :=
  (series_injective N).comp (incl_injective N)

instance : IsDomain (Aff N) :=
  Function.Injective.isDomain _ (affSeries_injective N)

lemma trace_poly [Weighted] (f : Aff N) :
    (∑ α, branch α f) ∈ (polyFull N).range := by
  apply invariant_poly
  · intro β
    simp_rw [map_sum, action_branch]
    exact Equiv.sum_comp (Equiv.mulRight β) (fun α => branch α f)
  · intro σ
    simp_rw [map_sum, auto_branch]
    exact Equiv.sum_comp _ (fun α => series N (branch α f))

lemma ev_jAff (z : ℍ) : ev N z (jAff N) = j z := rfl

lemma aeval_jAff_injective (N : ℕ) [NeZero N] :
    Function.Injective (aeval (jAff N) : ℚ[X] →ₐ[ℚ] Aff N) := by
  intro p q h
  apply Polynomial.funext
  intro r
  obtain ⟨z, hz⟩ := surj_j (algebraMap ℚ ℂ r)
  apply (algebraMap ℚ ℂ).injective
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, ← aeval_algebraMap_apply_eq_algebraMap_eval,
    ← hz, ← ev_jAff (N := N), aeval_algHom_apply, aeval_algHom_apply, h]

lemma polyFull_injective (N : ℕ) [NeZero N] : Function.Injective (polyFull N) :=
  (incl_injective N).comp (aeval_jAff_injective N)

/-! ## From traces to finiteness -/

section

variable {R B L ι : Type*} [CommRing R] [CommRing B] [Field L]
  [Algebra R L] [Fintype ι]

/-- The independence-of-characters argument: if a sum of ring homomorphisms
to L takes values in a finite R-module, so does any summand, provided
repetitions add without cancellation. -/
lemma summand_finite [CharZero L] (φ : ι → B →+* L) (i : ι)
    (M : Submodule R L) (hM : M.FG) (h : ∀ b, (∑ j, φ j b) ∈ M) :
    ∃ P : Submodule R L, P.FG ∧ ∀ b, φ i b ∈ P := by
  classical
  have isolate (s : Finset ι) (hs : ∀ j ∈ s, φ j ≠ φ i) :
      ∃ (w : ι → L) (c : L), c ≠ 0 ∧ (∀ j, φ j = φ i → w j = c) ∧ (∀ j ∈ s, w j = 0) ∧
        ∃ P : Submodule R L, P.FG ∧ ∀ b, (∑ j, w j * φ j b) ∈ P := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1, 1, one_ne_zero, fun _ _ => rfl, by simp, M, hM, by simpa using h⟩
    | @insert k s _ ih =>
      simp only [Finset.forall_mem_insert] at hs
      obtain ⟨w, c, hc, e, z, P, hP, m⟩ := ih hs.2
      obtain ⟨a, ha⟩ : ∃ a, φ i a ≠ φ k a := by
        by_contra! bad
        exact hs.1 (RingHom.ext bad).symm
      let T := LinearMap.mulLeft R (φ k a)
      refine ⟨fun j => w j * (φ j a - φ k a), _, mul_ne_zero hc (sub_ne_zero.mpr ha),
        fun j hj => by dsimp only; rw [hj, e _ hj], ?_, _, hP.sup (hP.map T), fun b => ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp
        · dsimp only; rw [z j hj, zero_mul]
      · have eq : ∑ j, w j * (φ j a - φ k a) * φ j b =
            (∑ j, w j * φ j (a*b)) - φ k a * ∑ j, w j * φ j b := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        dsimp only
        rw [eq]
        exact sub_mem (Submodule.mem_sup_left (m _))
          (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := T) (m b)))
  obtain ⟨w, c, hc, e, z, P, hP, m⟩ := isolate {j | φ j ≠ φ i} (by simp)
  let t := Finset.univ.filter fun j => φ j = φ i
  have ht : t.Nonempty := ⟨i, by simp [t]⟩
  let d : L := t.card * c
  have hd : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr ht.card_pos.ne') hc
  refine ⟨_, hP.map (LinearMap.mulLeft R d⁻¹), fun b => ⟨_, m b, ?_⟩⟩
  change d⁻¹ * _ = _
  rw [inv_mul_eq_iff_eq_mul₀ hd]
  unfold d
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  simp only [t, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i hj; rw [hj, e j hj]
  · rename_i hj; rw [z j (by simp [hj]), zero_mul]

end

lemma finite_from_trace {R B L ι : Type*} [CommRing R] [CommRing B] [Field L]
    [CharZero L] [Fintype ι] [IsNoetherianRing R]
    (f : R →+* B) (φ : ι → B →+* L) (i : ι)
    (hi : Function.Injective (φ i)) (h : ∀ b, ∃ r, φ i (f r) = ∑ j, φ j b) :
    f.Finite := by
  let := f.toAlgebra
  let := ((φ i).comp f).toAlgebra
  have hm (b) : (∑ j, φ j b) ∈ R ∙ (1:L) := by
    obtain ⟨r, hr⟩ := h b
    exact Submodule.mem_span_singleton.mpr ⟨r, by rw [Algebra.smul_def, mul_one, ← hr]; rfl⟩
  obtain ⟨P, hP, m⟩ := summand_finite φ i _ (Submodule.fg_span_singleton _) hm
  have := Module.Finite.iff_fg.mpr hP
  let F : B →ₐ[R] L := { φ i with commutes' := fun _ => rfl }
  exact Module.Finite.of_injective (F.toLinearMap.codRestrict P m)
    fun _ _ he => hi (congrArg Subtype.val he)

variable [Weighted]

theorem j_finite (N : ℕ) [NeZero N] :
    (aeval (jAff N) : ℚ[X] →ₐ[ℚ] Aff N).toRingHom.Finite := by
  refine finite_from_trace _ (fun α => ((series N).comp (branch α)).toRingHom) 1 ?_ ?_
  · intro f g h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, branch_one] at h
    exact affSeries_injective N h
  · intro f
    obtain ⟨p, hp⟩ := trace_poly f
    refine ⟨p, ?_⟩
    change series N (branch 1 _) = ∑ α, series N (branch α f)
    rw [branch_one, ← map_sum, ← hp]; rfl

/-! ## Characteristic polynomial -/

lemma exists_orbit (f : Aff N) :
    ∃ p : Polynomial ℚ[X],
      p.map (polyFull N).toRingHom = ∏ α, (X - C (branch α f)) := by
  apply (mem_map_range (polyFull N).toRingHom
    (p := ∏ α, (X - C (branch α f)))).mpr
  intro n
  apply invariant_poly
  · intro β
    change (action β).toRingHom _ = _
    rw [← coeff_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, action_branch]
    exact congrArg (fun p => p.coeff n)
      (Equiv.prod_comp (Equiv.mulRight β) (fun α => X - C (branch α f)))
  · intro σ
    change auto σ ((series N).toRingHom _) = (series N).toRingHom _
    simp only [← coeff_map, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, auto_branch]
    rw [Equiv.prod_comp _ (fun α => X - C (series N (branch α f)))]

/-- The characteristic polynomial over ℚ[j], roots the orbit with multiplicity. -/
def orbit (f : Aff N) : Polynomial ℚ[X] :=
  Classical.choose (exists_orbit f)

lemma map_orbit (f : Aff N) :
    (orbit f).map (polyFull N).toRingHom = ∏ α, (X - C (branch α f)) :=
  Classical.choose_spec (exists_orbit f)

lemma orbit_monic (f : Aff N) : (orbit f).Monic := by
  rw [Function.Injective.monic_map_iff (f := (polyFull N).toRingHom)
    (polyFull_injective N), map_orbit]
  exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

lemma orbit_natDegree (f : Aff N) : (orbit f).natDegree = Fintype.card (Deck N) := by
  rw [← (orbit_monic f).natDegree_map (polyFull N).toRingHom, map_orbit,
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

variable {L : Type*} [CommRing L] [Algebra ℚ L]

def atJ (t : L) (f : Aff N) : L[X] :=
  (orbit f).map (aeval t).toRingHom

lemma coeff_atJ (t : L) (f : Aff N) (i : ℕ) :
    (atJ t f).coeff i = aeval t ((orbit f).coeff i) :=
  coeff_map ..

lemma monic_atJ (t : L) (f : Aff N) : (atJ t f).Monic :=
  (orbit_monic f).map _

lemma natDegree_atJ [Nontrivial L] (t : L) (f : Aff N) :
    (atJ t f).natDegree = Fintype.card (Deck N) :=
  ((orbit_monic f).natDegree_map _).trans (orbit_natDegree f)

lemma map_atJ (χ : Aff N →ₐ[ℚ] L) (f : Aff N) :
    (atJ (jAff N) f).map χ.toRingHom = atJ (χ (jAff N)) f := by
  ext i
  rw [coeff_map, coeff_atJ, coeff_atJ, aeval_algHom_apply]
  rfl

lemma eval_atJ_base (f : Aff N) : (atJ (jAff N) f).eval f = 0 := by
  apply incl_injective N
  change (incl N).toRingHom _ = (incl N).toRingHom 0
  rw [map_zero, ← eval₂_at_apply, ← eval_map, atJ, map_map]
  change ((orbit f).map (polyFull N).toRingHom).eval _ = 0
  rw [map_orbit, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by
    rw [eval_sub, eval_X, eval_C, branch_one]; exact sub_self _)

lemma eval_atJ (χ : Aff N →ₐ[ℚ] L) (f : Aff N) :
    (atJ (χ (jAff N)) f).eval (χ f) = 0 := by
  rw [← map_atJ, eval_map]
  change eval₂ _ (χ.toRingHom f) _ = _
  rw [eval₂_at_apply, eval_atJ_base, map_zero]

lemma atJ_complex (z : ℍ) (f : Aff N) :
    atJ (j z) f = ∏ α : Deck N, (X - C (f.val (rep α • z))) := by
  let χ := (Pi.evalAlgHom ℚ _ z).comp (fullAlgebra N).val
  rw [← ev_jAff (N := N), ← map_atJ]
  change (atJ _ _).map (χ.toRingHom.comp (incl N).toRingHom) = _
  rw [← map_map, atJ, map_map (g := (incl N).toRingHom)]
  change ((orbit f).map (polyFull N).toRingHom).map _ = _
  rw [map_orbit, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [Polynomial.map_sub, map_X, map_C]
  change X - C ((f.val ∣[(0:ℤ)] rep α) z) = _
  rw [slash_weight_zero]

theorem ev_surjective (N : ℕ) [NeZero N] : Function.Surjective (ev N) := by
  intro χ
  obtain ⟨z, hz⟩ := surj_j (χ (jAff N))
  let W (α : Deck N) := χ.toLinearMap.eqLocus (ev N (rep α • z)).toLinearMap
  by_contra! bad
  have hw (α) : W α ≠ ⊤ := by
    intro h
    apply bad (rep α • z)
    apply AlgHom.toLinearMap_injective
    exact (LinearMap.eqLocus_eq_top.mp h).symm
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hw
  have h := eval_atJ χ f
  rw [← hz, atJ_complex, eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨α, -, h⟩ := h
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
  exact hf α h

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
