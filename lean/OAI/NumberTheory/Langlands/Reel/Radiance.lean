module

public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.Reel.Resolve
public import OAI.NumberTheory.Langlands.FRep.GeomBasic

import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Eigenvalue bounds for acquisition

From P7's good-prime theorem on simple geometric representations,
both it and its dual. In either orientation obtain the finite field
of coefficients, norm from weight, and integrality at a sufficiently
large Tate twist. Merge across orientations.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel
open _root_.Filter WeightMonodromy

variable [PeriodRings] [GeoAPI] [GoodPrimeTheorem]
    {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]
    {X : FRep (QpBar ℓ) (AbsGal F)} {ι : QpBar ℓ ≃+* ℂ} {w : ℤ}

omit [GoodPrimeTheorem] in
private lemma effective (g : X.Geometric) : ∀ᶠ d : ℕ in atTop, (X.tate d).Effective := by
  have b : ∀ᶠ d : ℕ in atTop, ∀ τ, ∀ a ∈ X.ht τ, 0 ≤ a + d :=
    eventually_all.mpr fun τ => (eventually_all_finite (X.ht τ).finite_toSet).mpr fun a _ => by
      filter_upwards [eventually_ge_atTop a.natAbs] with d hd; omega
  filter_upwards [b] with d hd τ a h
  rw [g.ht_tate] at h
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  exact hd τ i hi

private lemma integral (g : X.Geometric) (s : X.Simple) (d : ℕ) (e : (X.tate d).Effective) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ a ∈ X.aFrobRoots v, IsIntegral ℤ ((v.q : QpBar ℓ)^d * a) := by
  have q := GoodPrimeTheorem.simple (g.tate d) (s.twist _)
  have n : ∀ᶠ v : FinPlace F in cofinite, v.p.val ≠ ℓ :=
    eventually_cofinite.mpr ((FinPlace.finite_over F ⟨ℓ,Fact.out⟩).subset
      fun _ h => Subtype.ext (not_not.mp h))
  filter_upwards [q.integral e,n] with v i nv a ha
  apply i
  rw [FRep.aFrobRoots,FRep.tate,X.roots_twist,cycloPow,v.cycloPowOver_aFrob nv,zpow_natCast]
  exact Multiset.mem_map.mpr ⟨a,ha,rfl⟩

private lemma arithmetic (g : X.Geometric) (s : X.Simple) (wt : X.HasWeight ι w)
    (d : ℕ) (e : (X.tate d).Effective) :
    ∃ (E : IntermediateField ℚ (QpBar ℓ)) (_ : FiniteDimensional ℚ E),
      ∀ᶠ v : FinPlace F in cofinite, Lights X w E d v v.aFrob (Real.log v.q) := by
  have q := GoodPrimeTheorem.simple g s
  let j : AlgClosure ℚ →ₐ[ℚ] QpBar ℓ := IsAlgClosed.lift
  obtain ⟨E,fd,r⟩ := q.field j.toRingHom
  refine ⟨E.map j, (E.equivMap j).toLinearEquiv.finiteDimensional,?_⟩
  filter_upwards [r,q.weight,FRep.hasWeight_iff_arithmetic.mp wt,integral g s d e]
    with v o p wv i
  refine ⟨fun n => ?_, fun h => i _ h, fun {z} h σ => ?_⟩
  · obtain ⟨x,hx,c⟩ := ((rootsOver_iff_coeff (X.charpoly_monic _) (IsAlgClosed.splits _)).mp o) n
    exact ⟨x,hx,c.symm⟩
  · have a := p z h
    rw [(a.map σ).norm, ← (a.map ι).norm,wv z h, Real.rpow_def_of_pos (by exact_mod_cast v.q_pos)]
    push_cast
    congr 1
    ring

theorem radiance (g : X.Geometric) (s : X.Simple) (wt : X.HasWeight ι w) :
    Radiance X w := by
  obtain ⟨d,ex,ey⟩ := ((effective g).and (effective g.dual)).exists
  obtain ⟨E,fe,a⟩ := arithmetic g s wt d ex
  obtain ⟨L,fl,b⟩ := arithmetic g.dual s.dual wt.dual d ey
  refine ⟨E ⊔ L,E.finiteDimensional_sup L,d,?_⟩
  filter_upwards [a,b] with v av bv
  constructor
  · exact {av with coeff := fun i => (le_sup_left : E ≤ E ⊔ L) (av.coeff i) }
  · have poly : X.charpoly v.gFrob = X.dual.charpoly v.aFrob := by
      rw [v.gFrob_eq,X.charpoly_dual]
    have roots : X.roots v.gFrob = X.dual.roots v.aFrob := congrArg Polynomial.roots poly
    constructor
    · intro i
      rw [poly]
      exact (le_sup_right : L ≤ E ⊔ L) (bv.coeff i)
    · intro z h; exact bv.integral (roots ▸ h)
    · intro z h σ
      rw [bv.pure (roots ▸ h)]
      simp

end OAI.NumberTheory.Langlands.Reel
