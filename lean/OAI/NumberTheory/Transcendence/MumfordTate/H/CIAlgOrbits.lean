module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgFamilySpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCohomSpec

import Mathlib.AlgebraicGeometry.FunctionField
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCounts

/-!
# Orbit results

Deduce integral scheme and cancellation for forms. Then finish the
argument that stabilizers act faithfully on normal directions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

section

variable {X : Scheme.{0}} [IsIntegral X] {L : X.Line} {s : X.Raw}


lemma zero_generic (hs : L.Reg s) (h : s (genericPoint X) = 0) : s = 0 := by
  funext x
  obtain ⟨u,hu⟩ := L.exists_frame' x
  obtain ⟨U,hx,t,ht⟩ := hu.frame_iff'.mp (hs x)
  have hz := (genericPoint_specializes x).mem_open U.isOpen hx
  have ge : t = 0 := by
    apply germ_injective_of_isIntegral X _ hz
    change X.germOs _ _ hz t = X.germOs _ _ hz 0
    rw [← ht, Pi.mul_apply, h, mul_zero, map_zero]
  have he : (u⁻¹.val * s) x = 0 := by rw [ht x hx, ge, map_zero]
  calc
    s x = (u.val * (u⁻¹.val * s)) x := by rw [← mul_assoc, Units.mul_inv, one_mul]
    _ = 0 := by rw [Pi.mul_apply, he, mul_zero]

end

variable {P : Format} {K : Type} [Field K]

namespace Eqns.Cohom

open MvPolynomial

variable {f : Eqns P K} (hf : f.Cohom)
include hf

public theorem nonempty_scheme : Nonempty f.scheme.X := by
  by_contra! h
  have h1 := isHomogeneous_one P.J K
  exact one_ne_zero (f.zero_of_low h1
    (hf.kernel h1 (funext fun x => isEmptyElim x)) P.pos)


public theorem connected_scheme : ConnectedSpace f.scheme.X := by
  classical
  refine connectedSpace_iff_clopen.mpr ⟨hf.nonempty_scheme, fun U hU => ?_⟩
  let s : f.scheme.X.Raw := fun x => if x ∈ U then 1 else 0
  have hs : (f.O1 ^ (0 : ℕ)).Reg s := by
    rw [pow_zero]
    intro x
    apply LineBundle.one_regAt.mpr
    apply Scheme.RegAt.to𝒪
    by_cases hx : x ∈ U
    · exact (f.scheme.X.regAt_one x).congr
        (Filter.eventually_of_mem (hU.isOpen.mem_nhds hx) (fun _ hy => (ite_eq_left hy).symm))
    · exact (f.scheme.X.regAt_zero x).congr
        (Filter.eventually_of_mem (hU.isClosed.isOpen_compl.mem_nhds hx)
          (fun _ hy => (ite_eq_right hy).symm))
  obtain ⟨p,hp,e⟩ := hf.sections _ hs
  obtain ⟨a,rfl,_⟩ := HMap.exists_scalar (i := 0) ⟨hp,by simp⟩ le_rfl
  rw [pol_C] at e
  by_cases ha : a = 0
  · rw [ha, map_zero] at e
    left
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      zero_ne_one ((congrFun e x).trans (ite_eq_left hx))
  · right
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    exact ((map_ne_zero ((Pi.evalRingHom _ x).comp f.scheme.π.spCoord)).mpr ha)
      ((congrFun e x).trans (ite_eq_right hx))

public theorem integral_scheme (hg : f.Good) :
    AlgebraicGeometry.IsIntegral f.scheme.X :=
  have := hf.connected_scheme
  have := hg.smooth
  f.scheme.π.isIntegral_of_smooth

public theorem prime_forms (hg : f.Good) {p q : MvPolynomial P.J K} {d e}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e)
    (h : p * q ∈ f.ideal) : p ∈ f.ideal ∨ q ∈ f.ideal := by
  have := hf.integral_scheme hg
  let x := genericPoint f.scheme.X
  have : IsDomain (f.scheme.X.Os x) :=
    inferInstanceAs (IsDomain (f.scheme.X.presheaf.stalk x))
  have hz : f.pol p x * f.pol q x = 0 := by
    rw [← Pi.mul_apply, ← map_mul]
    exact congrFun (f.ideal_le_ker h) x
  rcases mul_eq_zero.mp hz with a | b
  · exact .inl (hf.kernel hp (zero_generic (f.reg_pol hp) a))
  · exact .inr (hf.kernel hq (zero_generic (f.reg_pol hq) b))

end Eqns.Cohom


namespace Blind.Normal

open MvPolynomial

theorem cancel (S : Normal P) : S.Cancel := by
  intro s p d hp h
  induction s using Multiset.induction with
  | empty => simpa using h
  | cons i s ih =>
    rw [letter_cons, mul_assoc] at h
    have hi := isHomogeneous_X ℂ i
    rcases S.coh.prime_forms S.cond.good hi ((homogeneous_letter s).mul hp) h with a | b
    · exact (X_ne_zero i (S.f.zero_of_low hi a P.two_le)).elim
    · exact ih b

end Blind.Normal

public theorem OrbitSpec.assemblyStep [FamilySpec] [CICohom] : OrbitSpec where
  lift_of_map := Eqns.lift_of_map_field
  motions := Movement.motions
  aut hm hr hP f hf hl g hg hne := by
    by_contra hn
    have cond : Blind.Condition g f := by
      refine ⟨hf,hg,fun d e h => ?_⟩
      obtain ⟨A,hd⟩ := FamilySpec.line hf d
      by_contra ne
      exact hn ⟨d,e,A,ne,hd,(h A).good_iff.mp hd,h A⟩
    obtain ⟨S⟩ := Blind.normalize hm cond hl hne
    exact Blind.Counts.impossible S S.cancel hm hP hr

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
