module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.Classes
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.FacePeriod
public import OAI.NumberTheory.Transcendence.Deep.Leading.Criterion
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Word class from a form on the top power

All signs from simplex testing are absorbed into the class.
See also `MumfordTate.KZ.DR` and `SimplexCompare` for very similar constructions.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open OAI.NumberTheory.Transcendence

open Analytic

attribute [local irreducible]
  DiffSpace.derived
  DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.toForm

namespace AlgebraicGeometry.SFT

lemma plot_pairPt {T : Type} [TopologicalSpace T] [Plots T]
    {S : Scheme.{0}} {s : S.pt ℂ} {X Y : SFT S} {k : Reg}
    {a : T → X.pt s} {b : T → Y.pt s} {t : T}
    (ha : RegAt k a t) (hb : RegAt k b t) :
    RegAt k (fun z => pairPt (a z) (b z)) t :=
  ((prod_pb X Y).regAt_anPair_iff (fst X Y).over).mpr
    ⟨ha.congr (.of_forall fun _ => (fst_pairPt _ _).symm),
      hb.congr (.of_forall fun _ => (snd_pairPt _ _).symm)⟩

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

open Geo Cell SFT

variable {n : ℕ}

lemma smoothAt_pwPoint {T : Type} [TopologicalSpace T] [Plots T]
    {S : Scheme.{0}} {s : S.pt ℂ} {X : SFT S}
    (u : T → Fin n → X.pt s) (t : T) (h : ∀ i, SmoothAt (fun z => u z i) t) :
    SmoothAt (fun z => pwPoint (u z)) t := by
  induction n with
  | zero => exact regAt_const
  | succ n ih =>
    exact plot_pairPt (ih _ (fun _ => h _)) (h (Fin.last n))

namespace Curve

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]

variable (k A) in
abbrev power (n : ℕ) := pw (aff k A) n

lemma smooth_power : Smooth (power k A n).π := by
  induction n with
  | zero => exact inferInstanceAs (Smooth (𝟙 _))
  | succ n h =>
    have := SmoothCurve.smooth_aff k A
    exact smooth_prod (X := power k A n) (Y := aff k A)

lemma rdim_power (p : (power k A n).X) : (power k A n).π.rdim p = n := by
  induction n with
  | zero => exact rdim_base p
  | succ n ih =>
    have := SmoothCurve.smooth_aff k A
    have : Smooth (power k A n).π := smooth_power
    exact (rdim_prod (X := power k A n) (Y := aff k A) p).trans
      (congrArg₂ _ (ih _) (SmoothCurve.rdim_aff _))

variable (x y : Sol (.id k) A) (z : (power k A n).AlgForms.E n)

lemma smooth_raw (i : Raw.Idx n) : Smooth ((raw x y n).X i).π :=
  smooth_power

lemma cycle_raw (c : ((raw x y n).coh (NΓ k)).E 0) :
    ((raw x y n).coh (NΓ k)).Cycle c := by
  apply coh_ext'
  intro i j h
  have := smooth_raw x y i
  refine (NΓ_subsingleton_high ((raw x y n).X i) (i := j) ?_).elim _ _
  intro p
  erw [show _ = i.1 from rdim_power p]
  rw [Raw.cell_deg] at h
  omega

abbrev topIdx (n) := Raw.idx n le_rfl

open Classical in
def cochain : ((raw x y n).coh (NΓ k)).E 0 where
  val := Pi.single (topIdx n) (Pi.single (n : ℤ) z)
  supp i j h := by
    by_cases hi : i = topIdx n
    · subst i
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (show j ≠ (n : ℤ) from by
        rintro rfl; exact h (neg_add_cancel _))]
    · rw [Pi.single_eq_of_ne hi]; rfl

lemma cochain_top : (cochain x y z).val (topIdx n) n = z := by
  classical
  dsimp only [cochain]
  erw [Pi.single_eq_same, Pi.single_eq_same]

lemma cochain_ne {i : Raw.Idx n} (h : i ≠ topIdx n) (j) :
    (cochain x y z).val i j = 0 := by
  classical
  simp [cochain, h]

def topClass : (raw x y n).HD 0 :=
  FaceData.weight n •
    (raw x y n).fromForms 0 (((raw x y n).coh (NΓ k)).cl (cochain x y z))

lemma topClass_mem_FD [LogGammaInj] (h : (power k A n).ExtendsLog z) :
    topClass x y z ∈ (raw x y n).FD 0 n := by
  refine zsmul_mem (AsLog.mem_FD (.mk ?_) (cycle_raw x y (cochain x y z))) _
  intro i j hj
  by_cases hi : i = topIdx n
  · subst i
    have e : j = n := neg_add_eq_zero.mp hj |>.symm
    subst j
    rw [cochain_top]
    exact ⟨h, fun h' => (lt_irrefl _ h').elim⟩
  · rw [cochain_ne _ _ _ hi]
    exact ⟨extendsLog_zero _ _, fun _ => rfl⟩

variable {x y} {s : k →+* ℂ}

/-- Plot evaluating an affine path at n different times. -/
def sweep (p : Path (x.extend s) (y.extend s)) (t : Fin n → ℝ) :
    (power k A n).pt (Sp.pt s) :=
  pwPoint (fun i => (p.extend (t i)).affPt)

lemma sweep_smooth {p : Path (x.extend s) (y.extend s)} (hp : ∀ t, SmoothAt p.extend t)
    (t : Fin n → ℝ) : SmoothAt (sweep p) t :=
  smoothAt_pwPoint _ _ (fun i => (Sol.regAt_affPt _).comp ((hp _).comp (regAt_apply i)))

lemma get_sweep (p : Path (x.extend s) (y.extend s)) (t : Fin n → ℝ) (i) :
    (get (aff k A) i).pt (sweep p t) = (p.extend (t i)).affPt :=
  get_pwPoint (fun i => (p.extend (t i)).affPt) i

open Betti

lemma sweep_times (p : Path (x.extend s) (y.extend s)) (u : simplex n) :
    sweep p (times u) = Raw.simplexOfPath (affPath x y p) n u := rfl

lemma eval_topClass [Geo.Comparison] {p : Path (x.extend s) (y.extend s)}
    (hp : ∀ t, SmoothAt p.extend t) :
    Raw.eval (affPath x y p) ((raw x y n).period s 0 (topClass x y z)) =
      ∫ t in ordered n, Ext.eval timeVector ((asForm s z).eval (sweep p) t) := by
  let g := Raw.sectionOfPath (affPath x y p) n
  have hg : ∀ i, SmoothSimplex (g.atSing i) :=
    fun _ => ⟨sweep p, fun _ _ => sweep_smooth hp _, sweep_times p⟩
  rw [topClass, map_zsmul, map_zsmul]
  change _ • g.evalH _ = _
  rw [g.evalH_period_fromForms hg (smooth_raw x y) (cycle_raw _ _ (cochain x y z))]
  erw [Fintype.sum_eq_single (topIdx n)]
  · erw [cochain_top, ← mul_smul, FaceData.weight_mul, one_smul]
    exact Form.integrate_eq _ _ (fun _ _ => sweep_smooth hp _) (sweep_times p)
  · intro i hi
    rw [cochain_ne _ _ _ hi, map_zero, map_zero, smul_zero]

end Curve
end OAI.NumberTheory.Transcendence.Curves.Cobar
