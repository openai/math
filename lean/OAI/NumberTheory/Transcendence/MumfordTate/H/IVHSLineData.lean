module

public import OAI.NumberTheory.Transcendence.Geo.Log.Dx

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSParam
public import OAI.NumberTheory.Transcendence.Geo.Katz.LogConn
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.QC.Disk
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.Log.SmoothPull
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial

/-!
# Chart input for Katz connection on the line

On a smooth family (units log structures) the parameter
differential provides transverse data. The analytic probe
gives a disk map.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory

namespace Param

open LogSch

variable (P : Param)

abbrev base := units (Sp P.R)

def proj : P.base ⟶ units (Sp ℂ) := unitsMap P.abs

def dt : P.proj.OneForm :=
  P.proj.family.diff.dx (spScalars P.R P.t)

lemma hasDeriv_t :
    LogFam.HasDeriv P.proj P.dt (spScalars P.R P.t) (spScalars P.R 1) := by
  rw [map_one]
  intro x
  exact (one_smul (P.base.X.Os x) (P.dt x ())).symm

lemma hasDeriv_const (a : ℂ) :
    LogFam.HasDeriv P.proj P.dt (spScalars P.R (algebraMap ℂ P.R a))
      (spScalars P.R 0) := by
  have he : P.proj.mapSec (spScalars ℂ a) = spScalars P.R (algebraMap ℂ P.R a) :=
    P.proj.mapSec_spScalars _ ((Category.comp_id _).trans (Category.id_comp _).symm) _
  rw [map_zero, ← he]
  exact .constBase _

private lemma chart_t (x : P.base.X) :
    P.proj.hom.Chart x (fun _ : Unit => spScalars P.R P.t x ()) := by
  rw [spScalars, Scheme.Hom.spSections_apply, Scheme.Hom.spStalk_apply,
    Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  change P.abs.Chart x (fun _ : Unit => Sp.raw P.t x)
  apply Sp.chart_map (z := fun _ : Unit => P.t)
  · exact (Sp.fp_map_iff _).mp (inferInstanceAs (LocallyOfFinitePresentation P.abs))
  · rw [IsScalarTower.algebraMap_eq ℂ (Polynomial ℂ) P.R]
    have he : (algebraMap (Polynomial ℂ) P.R).FormallyEtale :=
      RingHom.formallyEtale_algebraMap.mpr
        (Algebra.FormallyEtale.of_isLocalization (Submonoid.powers P.D))
    exact he.formalChart_polynomial Polynomial.X (by simp)

private lemma dt_basis (x : P.base.X) :
    ∃ b : Module.Basis Unit (P.base.X.Os x) (P.proj.family.diff.stalk x).Omega,
      b () = P.dt x () := by
  have s : P.proj.IsStrict := unitsMap_strict _
  exact ⟨P.proj.family.strictBasis (s x) (P.chart_t x),
    P.proj.family.strictBasis_apply (s x) (P.chart_t x) ()⟩

lemma transverse {J : Type*} [Category* J] (X : J ⥤ SchFT P.R)
    (sm : ∀ j, Smooth (X.obj j).π) :
    LogFam.Transverse (X ⋙ LogFam.ofSFT (Sp P.R)) P.proj P.dt where
  span x z := by
    obtain ⟨b, hb⟩ := P.dt_basis x
    have h := b.sum_repr z
    rw [Fintype.sum_unique] at h
    exact ⟨_, hb ▸ h⟩
  unimodular j := by
    apply LogFam.unimodular_strict
    · exact unitsMap_strict _
    · exact Scheme.Hom.smooth_iff_forall_smoothAt.mp (sm j)
    · intro x
      obtain ⟨b, hb⟩ := P.dt_basis x
      exact ⟨b.coord (), by rw [← hb]; simp⟩

variable (U : TopologicalSpace.Opens ℂ) (h : ∀ z ∈ U, P.Good z)

def diskMap (h : ∀ z ∈ U, P.Good z) : P.R →+* HolFunc U :=
  HolFunc.polyAway P.R (.id _) P.D (fun z => by
    rw [Polynomial.eval₂_id]
    exact h z z.2)

lemma isDiskMap :
    QC.IsDiskMap (.id _) (algebraMap ℂ P.R) P.t (P.diskMap U h) :=
  HolFunc.isDiskMap_polyAway ..

lemma diskPt (z : U) :
    QC.diskPt (P.diskMap U h) z = Sp.pt (P.ev z (h z z.2)) := by
  unfold QC.diskPt
  refine congrArg Sp.pt (P.ev_ext (fun a => ?_) ?_)
  · rw [P.ev_const, RingHom.comp_apply, (P.isDiskMap U h).map_base]
    rfl
  · rw [P.ev_t, RingHom.comp_apply, (P.isDiskMap U h).map_coord]
    rfl

lemma diskMap_apply (z : U) (r : P.R) :
    P.diskMap U h r z = P.ev z (h z z.2) r := by
  rw [← QC.diskPt_eval, diskPt, Sp.toRingHom_pt]

end Param
end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
