module

import OAI.NumberTheory.Langlands.ResidueGalSurjective
import OAI.NumberTheory.Langlands.FinPlace.Residue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Count
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Realization

/-!
# Averaging finite-field formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


open Special

variable [Cohomology] [FiniteDimensionality]
variable {k : Type} [Field k] [Finite k]
  (ℓ : ℕ) [Fact ℓ.Prime]
  (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω]
  [NeZero (ℓ : Ω)]

def twistedTrace (m : ℕ) (φ : Ω ≃ₐ[k] Ω) : TraceTest k (QpBar ℓ) :=
  (RepTrace.character _ φ).test m Ω

abbrev phiPow (k Ω : Type) [Field k] [Finite k] [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] (n : ℕ) := ((finiteFrob k Ω)⁻¹^n)

structure FiberFormula (P : Datum k ℂ) (d n : ℕ) : Prop where
  finite (g : P.G) : Finite (P.Twisted Ω n g)
  action (g) :
    ∑ m ∈ Finset.range (2*d+1), (-1 : QpBar ℓ)^m *
      twistedTrace ℓ Ω m (phiPow k Ω n) P.total (P.right g) =
      (Nat.card (P.Twisted Ω n g) : QpBar ℓ)
  pair (i j) (e : i+j=2*d) (g) :
    twistedTrace ℓ Ω j (phiPow k Ω n) P.total (P.right g) =
      ((Nat.card k : QpBar ℓ)^n)^d *
      twistedTrace ℓ Ω i (phiPow k Ω n)⁻¹ P.total (P.right g⁻¹)


/-- External-facing finite-field input. -/
def FiberLaws : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    [IsAlgClosed Ω] [NeZero (ℓ : Ω)]
    (P : Datum k ℂ) (d : ℕ), PureDim P.total.obj.left d →
    ∀ n, 0 < n → FiberFormula ℓ Ω P d n

variable {ℓ Ω}

namespace FiberFormula

variable (c : ℂ →+* QpBar ℓ)
  {d n : ℕ} {P : Datum k ℂ} (h : FiberFormula ℓ Ω P d n)
include h

lemma count_test :
    c (P.count Ω n) = ∑ m ∈ Finset.range (2*d+1), (-1 : QpBar ℓ)^m *
      P.test (twistedTrace ℓ Ω m (phiPow k Ω n)) c false := by
  rw [Datum.count, map_mul, map_sum, map_inv₀, map_natCast]
  simp_rw [map_mul, map_natCast, ← h.action, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Datum.test, mul_left_comm ((-1)^m), Finset.mul_sum (a := (-1 : QpBar ℓ)^m)]
  simp only [mul_assoc]
  rfl

lemma pair_test (i l) (e : i+l=2*d) :
    P.test (twistedTrace ℓ Ω l (phiPow k Ω n)) c true =
      ((Nat.card k : QpBar ℓ)^d)^n *
      P.test (twistedTrace ℓ Ω i (phiPow k Ω n)⁻¹) c false := by
  rw [Datum.test, Datum.test, pow_right_comm, mul_left_comm (((_ : QpBar ℓ)^n)^d),
    Finset.mul_sum (a := ((_ : QpBar ℓ)^n)^d)]
  refine congrArg _ (Fintype.sum_equiv (Equiv.inv P.G) _ _ (fun g => ?_))
  rw [h.pair i l e g, mul_assoc]
  rfl

end FiberFormula

namespace CoeffSystem

variable {F E : Type} [Field F] [NumberField F] [Field E]
  {L : CoeffSystem F E} {σ : E →+* ℂ} {v : FinPlace F}

local notation "k₀" => resField v.Comp
local notation "k₁" => resField (AlgClosure v.Comp)
local notation "r" => ContinuousMonoidHom.toMonoidHom (residueGal v.Comp (AlgClosure v.Comp))

structure SpecialFormula (d : ℕ) (M : L.GoodModel σ v) : Prop where
  dim (i) : PureDim (M.special.obj i).total.obj.left d
  test {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k₁)]
    (ι : QpBar ℓ ≃+* ℂ)
    (T : RepTrace (QpBar ℓ) (AbsGal v.Comp)) (m : ℕ) (dual : Bool) :
    T.weight (((if dual then L.system.dual else L.system).rep σ m ι).loc v) =
    M.special.test ((T.pull r).test m k₁) ι.symm.toRingHom dual

omit [Cohomology] [FiniteDimensionality] in
lemma invertible (ha : v.p.val ≠ ℓ) : NeZero (ℓ : k₁) := by
  have : (ℓ : k₀) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k₀ (resChar v.Comp).val, FinPlace.resChar_comp]
    rw [Nat.prime_dvd_prime_iff_eq v.p.property Fact.out]
    exact ha
  exact ⟨by simpa using (map_ne_zero (algebraMap k₀ k₁)).mpr this⟩

namespace SpecialFormula

omit [Cohomology] [FiniteDimensionality] in
private lemma factor_through {K G H : Type} [Field K] [CharZero K] [Group G] [Group H]
    (X : FRep K G) (f : G →* H) (s : RepTrace K H → K)
    (a : ∀ T : RepTrace K G, T.weight X = s (T.pull f)) (I : Subgroup G)
    (h : f.comp I.subtype = f.comp (1 : I →* G)) (g) (hg : g ∈ I) : X.ρ g = 1 := by
  have : (X.comp I.subtype).Iso (X.comp 1) := by
    refine RepTrace.iso_of (fun T => (a (T.pull I.subtype)).trans
      (Eq.trans ?_ (a (T.pull 1)).symm))
    exact congrArg (fun k => s (T.pull k)) h
  obtain ⟨e⟩ := this
  refine LinearMap.ext (fun x => e.injective ?_)
  change e ((X.comp I.subtype).ρ ⟨g,hg⟩ x) = e x
  rw [e.comm]
  exact congrArg (fun t : Module.End K X => t (e x)) (map_one X.ρ)

variable {d : ℕ} {M : L.GoodModel σ v} (h : SpecialFormula d M)
  (ι : QpBar ℓ ≃+* ℂ)
include h

lemma unramified (ha : v.p.val ≠ ℓ) (m) : (L.system.rep σ m ι).UnramifiedAt v := by
  have := invertible ha
  let X := (L.system.rep σ m ι).loc v
  let I := AbsGal.inertia v.Comp
  have trivial : (r).comp I.subtype = (r).comp (1 : I →* AbsGal v.Comp) := by
    ext1 g
    change residueGal _ _ g = r 1
    rw [map_one, residueGal_eq_frob, (AbsGal.mem_inertia _ _).mp g.property, map_one]
  exact factor_through X r (fun T => M.special.test (T.test m k₁) ι.symm.toRingHom false)
    (fun T => h.test ι T m false) I trivial

omit h [Cohomology] [FiniteDimensionality] in
private lemma char_pull {K G H : Type} [Field K] [Group G] [Group H]
    (X : FRep K G) (f : G →* H) (s : RepTrace K H → K)
    (a : ∀ T : RepTrace K G, T.weight X = s (T.pull f)) (g : G) :
    X.char g = s (RepTrace.character K (f g)) :=
  a (RepTrace.character K g)

lemma char [NeZero (ℓ : k₁)] (dual : Bool) (m) (g) :
    ((if dual then L.system.dual else L.system).rep σ m ι).char (v.loc.galMap g) =
    M.special.test (twistedTrace ℓ k₁ m (r g)) ι.symm.toRingHom dual :=
  char_pull (((if dual then L.system.dual else L.system).rep σ m ι).loc v) r
    (fun T => M.special.test (T.test m k₁) ι.symm.toRingHom dual)
    (fun T => h.test ι T m dual) g

omit h [Cohomology] [FiniteDimensionality] in
lemma phi (n : ℕ) : r ((AbsGal.gFrob v.Comp)^n) = phiPow k₀ k₁ n := by
  rw [map_pow]
  change residueGal _ _ _ ^ n = _
  rw [residueGal_eq_frob, AbsGal.degree_gFrob,
    ofAdd_neg, map_inv, ZHat.frob_one]

end SpecialFormula

lemma localResult {d : ℕ} (a : FiberLaws)
    (sp : ∀ v (M : L.GoodModel σ v), SpecialFormula d M) :
    L.LocalResult σ d where
  unramified ι v M away := (sp v M).unramified ι away
  zeta {ℓ} _ ι {v} M away := by
    have := invertible away
    have ff (n) (hn : 0 < n) (i) := a _ ℓ (resField (AlgClosure v.Comp)) _ _ ((sp v M).dim i) n hn
    refine M.special.isZeta_of_trace (Ω:=(resField (AlgClosure v.Comp))) (fun n hn i => (ff n hn i).finite)
      d _ _ _ ?_
    intro n hn
    apply ι.symm.injective
    rw [count, map_sum, map_sum]
    simp_rw [fun i => show ι.symm _ = _ from (ff n hn i).count_test ι.symm.toRingHom]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    erw [map_mul, map_pow, map_neg, map_one, RingEquiv.symm_apply_apply]
    have e := (sp v M).char ι false m ((AbsGal.gFrob v.Comp)^n)
    rw [map_pow, SpecialFormula.phi] at e
    rw [← Finset.mul_sum]
    exact congrArg (_ * ·) e.symm
  pair {ℓ} _ ι {v} M away i j e n hn := by
    have := invertible away
    have l := (sp v M).char ι true j ((AbsGal.gFrob v.Comp)^n)
    have b := (sp v M).char ι false i (((AbsGal.gFrob v.Comp)^n)⁻¹)
    rw [map_pow, SpecialFormula.phi] at l
    rw [map_inv,map_pow,map_inv, SpecialFormula.phi] at b
    refine l.trans (Eq.trans ?_ (congrArg (_ * ·) b.symm))
    rw [test,test,Finset.mul_sum,← v.resCard_comp]
    exact Finset.sum_congr rfl fun x _ =>
      (a _ ℓ _ _ _ ((sp v M).dim x) n hn).pair_test _ _ _ e

end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
