module

public import OAI.NumberTheory.ShaFiniteness.Descent.Lift

/-!
# Everywhere-local condition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Descent.Frame
open OAI.NumberTheory.RankCircuits EC Galois
open scoped Classical

variable {W : WeierstrassCurve ℚ} {E : Geo}
  (F : Frame W E.toModel) (j : Qbar →ₐ[ℚ] ℂ)
  (a : cocycles W ℚ Qbar)

section
variable {K : Type} [Field K] [CharZero K]
  {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]

omit [CharZero K] [CharZero Ω] in
private lemma local_restrict (i : Ω →+* ℂ) (g : AutC)
    (hg : ∀ x : K, g (i (algebraMap K Ω x)) = i (algebraMap K Ω x)) :
    ∃ σ : Gal(Ω/K), ∀ y, i (σ y) = g (i y) := by
  let := i.toAlgebra
  let := (i.comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω ℂ := .of_algebraMap_eq fun _ => rfl
  let g' : Gal(ℂ/K) := { g with commutes' := hg }
  exact ⟨g'.restrictNormal Ω,g'.restrictNormal_commutes Ω⟩


lemma liftZ_local (b : Qbar →ₐ[ℚ] Ω) (i : Ω →+* ℂ)
    (hi : ∀ x, i (b x) = j x) (h : res W K b (mkH a) = 0) :
    ∃ P : Pt, ∀ g : AutC,
      (∀ x : K, g (i (algebraMap K Ω x)) = i (algebraMap K Ω x)) →
      E.auto g P + F.liftZ j a g = P := by
  obtain ⟨P,hP⟩ := local_zero a b h
  refine ⟨-F.inclPt i P, fun g hg => ?_⟩
  obtain ⟨σ,hσ⟩ := local_restrict i g hg
  have he : resG K b σ = restrict j g := DFunLike.ext _ _ fun x => j.injective (by
    change j _ = j _
    rw [restrict_spec, ← hi, ← hi, resG_spec, hσ])
  rw [liftZ_apply, ← he, ← F.inclPt_act i b.toRingHom _ hi, hP, map_sub,
    inclPt_cov _ _ _ g hσ, map_neg]
  abel

end

variable (ha : mkH a ∈ Sha W)
include ha

lemma liftZ_pad (p : Nat.Primes) :
    ∃ (e : Pad p) (P : Pt), ∀ g, Fixes g (padQ e) →
      E.auto g P + F.liftZ j a g = P := by
  let CpEmbed : AlgebraicClosure (Padic p.val) →ₐ[Padic p.val] Cp p := IsAlgClosed.lift
  let b := embedding (Padic p.val)
  have := countable_alg Qbar
  obtain ⟨e,he⟩ := extend_pair_Cp j.toRingHom (CpEmbed.toRingHom.comp b.toRingHom)
  let i := e.symm.toRingHom.comp CpEmbed.toRingHom
  have hi (x) : i (b x) = j x :=
    (congrArg e.symm (he x).symm).trans (e.symm_apply_apply _)
  obtain ⟨P,hP⟩ := F.liftZ_local j a b i hi (sha_pad ha p)
  refine ⟨e,P,fun g hg => hP g fun x => ?_⟩
  have hh : i (algebraMap (Padic p.val) _ x) = padMap e x :=
    congrArg e.symm (CpEmbed.commutes x)
  rw [hh, fixes_padQ.mp hg]

lemma liftZ_ctr (p : Nat.Primes) :
    ∃ ctr : Pad p → Pt,
      (∀ (e : Pad p) (g : AutC), E.auto g (ctr (g.trans e)) + F.liftZ j a g = ctr e) ∧
      (∀ e g, Fixes g (padQ e) → E.auto g (ctr e) + F.liftZ j a g = ctr e) := by
  obtain ⟨e₀,P,hP⟩ := F.liftZ_pad j a ha p
  let f (e : Pad p) := e₀.trans e.symm
  let A (g : AutC) (Q : Pt) := E.auto g Q + F.liftZ j a g
  have mul (g h : AutC) (Q) : A g (A h Q) = A (g*h) Q := by
    simp only [A, E.auto_mul, liftZ_mul, map_add]
    abel
  refine ⟨fun e => A (f e) P, fun e g => ?_, fun e g hg => ?_⟩
  · have hh : g * f (g.trans e) = f e := RingEquiv.ext fun x => g.apply_symm_apply _
    exact (mul ..).trans (by rw [hh])
  · have hh : A ((f e)⁻¹ * (g * f e)) P = P := hP _ (fixes_padQ.mpr fun x => by
      have map : f e (padMap e₀ x) = padMap e x :=
        congrArg e.symm (e₀.apply_symm_apply _)
      change (f e).symm (g (f e (padMap e₀ x))) = _
      rw [map, fixes_padQ.mp hg, ← map, RingEquiv.symm_apply_apply])
    change A g (A (f e) P) = A (f e) P
    rw [mul, ← mul_inv_cancel_left (f e) (g * f e), ← mul, hh]

/-- Choose the embedding compatibly with the real place. -/
def base : Qbar →ₐ[ℚ] ℂ :=
  ((IsAlgClosed.lift : AlgebraicClosure ℝ →ₐ[ℝ] ℂ).restrictScalars ℚ).comp (embedding ℝ)

lemma liftZ_real :
    ∃ P : Pt, ∀ g : AutC, (∀ x : ℝ, g x = x) →
      E.auto g P + F.liftZ base a g = P := by
  let i : AlgebraicClosure ℝ →ₐ[ℝ] ℂ := IsAlgClosed.lift
  obtain ⟨P,hP⟩ := F.liftZ_local base a (embedding ℝ) i.toRingHom (fun _ => rfl) (sha_real ha)
  refine ⟨P, fun g hg => hP g fun x => ?_⟩
  change g (i _) = i _
  rw [i.commutes]
  exact hg x

/-- Lift a locally trivial representative to an everywhere-local twist. -/
lemma liftZ_twist : ∃ T : Twist E, T.coc = F.liftZ base a := by
  choose ctr cov fix using F.liftZ_ctr base a ha
  exact ⟨{
    coc := F.liftZ base a
    coc_mul := F.liftZ_mul base a
    coc_alg := F.liftZ_alg base a
    smooth := F.liftZ_smooth base a
    ctr := ctr _
    cov := cov _
    fix := fix _
    atInfinity := F.liftZ_real a ha
  },rfl⟩

omit ha

/-- The Tate–Shafarevich group maps into everywhere-local twists. -/
lemma liftH_twist {x} (hx : x ∈ Sha W) :
    F.liftH base x ∈ Set.range Twist.toClass := by
  obtain ⟨a,rfl⟩ := mkH_surjective x
  obtain ⟨T, hT⟩ := F.liftZ_twist a hx
  exact ⟨T, by rw [Twist.toClass, hT, liftH_mkH]⟩

end OAI.NumberTheory.ShaFiniteness.Descent.Frame

namespace OAI.NumberTheory.ShaFiniteness

/-- It suffices to prove finiteness of twists modulo coboundaries. -/
lemma reduceToTwists
    (h : ∀ E, (Set.range (Twist.toClass (E := E))).Finite) :
    MainStatement := by
  intro W hW
  obtain ⟨E,⟨F⟩⟩ := Descent.exists_frame W
  exact ((h E).preimage (F.liftH_injective Descent.Frame.base).injOn).subset
    (fun _ hx => F.liftH_twist hx)

end OAI.NumberTheory.ShaFiniteness
