module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Over
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.PointRestrict

/-!
# Connecting stage inertia and arithmetic inertia
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

variable {k : Type} [Field k] (C : Canvas k) [GalCompact C.K] [Stabilizers C.K]

/-- Stage stabilizers at S agree with arithmetic ones at S. -/
def World : Prop :=
  ∀ (S : Set Nat.Primes) (x),
    x ∈ C.D.circles.fixers S ↔
      ∃ p ∈ S, ∃ a : PlacePt C.K, a.rational = FinPlace.ratEquiv.symm p ∧ (1,x) ∈ a.D

namespace World
variable {C} (w : C.World)
include w

theorem subsets (S : Set Nat.Primes) (U : Set C.K) :
    C.D.circles.fixers S ⊆ U ↔
      ∀ p ∈ S, goodPrime C.K (FinPlace.ratEquiv.symm p) U := by
  constructor
  · intro h p hp a ha x hx
    exact h ((w _ _).mpr ⟨p,hp,a,ha,hx⟩)
  · intro h x hx
    obtain ⟨p,hp,a,ha,r⟩ := (w _ _).mp hx
    exact h p hp a ha x r

theorem has_iff (H : OpenSubgroup C.K) (S : Cof) :
    C.Has H (.right S) ↔
      ∀ p ∈ S.val, goodPrime C.K (FinPlace.ratEquiv.symm p) H := by
  rw [has_right_iff, C.D.circles.inertia_le _ _ H.isClosed, w.subsets]
  rfl

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {G : Type} [Group G]

/-- The condition on a representation precisely means killing time-zero
stabilizers of every retained place upstairs. -/
theorem kills_iff (f : KF C.K ι →* G) (S : Cof) :
    C.Kills f S ↔ ∀ v : FinPlace F, v.p ∈ S.val → goodAt C.K ι v f.ker := by
  constructor
  · intro h v hv a ha x hx
    apply h x
    refine (w _ _).mpr ⟨v.p,hv,a,?_,hx⟩
    rw [← a.restrict_rational ι, ha, ← v.restrict_rat]
    rfl
  intro h x hx
  obtain ⟨p,hp,a,ha,hx⟩ := (w _ _).mp hx
  have b := (a.restrict_rational ι).trans ha
  cases e : a.place ι with
  | finite v =>
    rw [e] at b
    have d : v.p = p := FinPlace.ratEquiv.symm.injective
      ((v.restrict_rat).symm.trans (Place.finite.inj b))
    exact h v (by rwa [d]) a e x hx
  | infinite _ =>
    rw [e] at b
    cases b

end World
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
