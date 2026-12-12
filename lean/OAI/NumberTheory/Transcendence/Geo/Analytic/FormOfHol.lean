module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDiagram
public import OAI.NumberTheory.Transcendence.Geo.Log.HolDiagram
public import OAI.NumberTheory.Transcendence.Geo.Log.UnitDlog
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSoft

/-! # The map from holomorphic to smooth forms

On a plot space there are sheaves of holomorphic forms (universal property,
chain rule relations) and of smooth forms (compatible forms on all plots).
We build the map on sheaves `Form.shOfHol` and on diagrams `PlotCat.holToSmooth`.

* `Form.ofHolOs x`: ring map from holomorphic function germs to smooth forms
* `Form.ofHol x`: CDGA hom from holomorphic form germs
* `Form.ofHol_of`, `ofHol_Dx`, `ofHol_Dlog` and `..._holGerm` variants
  for getting actual smooth forms

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X]
  {Y : Type} [TopologicalSpace Y] [Plots Y]
  {x : X} {U : Opens X} {f : X → ℂ}

/-! ## The map on function germs -/

theorem exists_holGerm (a : HolOs x) :
    ∃ (U : Opens X) (_ : x ∈ U) (f : X → ℂ), HolOn f U ∧ holGerm x f = a := by
  obtain ⟨U,hx,h⟩ := TopSite.exists_open_forall a.holAt_rep.eventually
  exact ⟨U,hx,a.rep,h,a.holGerm_rep⟩

theorem exists_holGerm₂ (a b : HolOs x) :
    ∃ (U : Opens X) (_ : x ∈ U) (f g : X → ℂ), HolOn f U ∧ HolOn g U ∧
      holGerm x f = a ∧ holGerm x g = b := by
  obtain ⟨U,h,f,hf,e⟩ := exists_holGerm a
  obtain ⟨V,k,g,hg,e'⟩ := exists_holGerm b
  exact ⟨U ⊓ V,⟨h,k⟩,f,g,hf.mono inf_le_left,hg.mono inf_le_right,e,e'⟩

private theorem exists_ofHolOs (x : X) :
    ∃ φ : HolOs x →ₐ[ℂ] stalk x, ∀ {U : Opens X} (hx : x ∈ U) {f : X → ℂ} (hf : HolOn f U),
      φ (holGerm x f) = germ hx (ofFun f hf.smoothOn) := by
  choose U h f hf he using (exists_holGerm (x := x))
  let G (a : HolOs x) := germ (h a) (ofFun (f a) (hf a).smoothOn)
  have H {V : Opens X} (hx : x ∈ V) {g : X → ℂ} (hg : HolOn g V) :
      G (holGerm x g) = germ hx (ofFun g hg.smoothOn) :=
    germ_ofFun_eq.mpr ((holGerm_eq_iff (hf _ (h _)) (hg hx)).mp (he _))
  have c (z : ℂ) : G (algebraMap ℂ _ z) = algebraMap ℂ _ z := by
    rw [← holGerm_const, H (show x ∈ (⊤ : Opens X) from trivial) regOn_const]
    simp
  refine ⟨{ toFun := G
            commutes' := c
            map_one' := by simpa using c 1
            map_zero' := by simpa using c 0
            map_mul' := ?_
            map_add' := ?_ }, H⟩
  · intro a b
    obtain ⟨V,hx,u,v,hu,hv,rfl,rfl⟩ := exists_holGerm₂ a b
    rw [H hx hu, H hx hv, ← holGerm_mul (hu hx) (hv hx),
      H hx (fun _ h => (hu h).mul (hv h)), ofFun_mul hu.smoothOn hv.smoothOn, map_mul]
  · intro a b
    obtain ⟨V,hx,u,v,hu,hv,rfl,rfl⟩ := exists_holGerm₂ a b
    rw [H hx hu, H hx hv, ← holGerm_add (hu hx) (hv hx),
      H hx (fun _ h => (hu h).add (hv h)), ofFun_add hu.smoothOn hv.smoothOn, map_add]

def ofHolOs (x : X) : HolOs x →ₐ[ℂ] stalk x := (exists_ofHolOs x).choose

theorem ofHolOs_holGerm (hx : x ∈ U) (hf : HolOn f U) :
    ofHolOs x (holGerm x f) = germ hx (ofFun f hf.smoothOn) :=
  (exists_ofHolOs x).choose_spec hx hf

theorem ofHolOs_mem (a : HolOs x) : ofHolOs x a ∈ (stalk x).deg 0 := by
  obtain ⟨U,hx,f,hf,rfl⟩ := exists_holGerm a
  rw [ofHolOs_holGerm hx hf]
  exact (hasDeg_ofFun _).germ _

theorem ofHolOs_injective : Function.Injective (ofHolOs x) := by
  intro a b
  obtain ⟨U,hx,u,v,hu,hv,rfl,rfl⟩ := exists_holGerm₂ a b
  rw [ofHolOs_holGerm hx hu, ofHolOs_holGerm hx hv, germ_ofFun_eq]
  exact holGerm_congr

theorem map_ofHolOs : (HolSheaf X).sheets.Map (sh X).sheets (fun x => ofHolOs x) := by
  apply Sheets.map_of_regAt
  intro x s hs
  obtain ⟨f,hf,e⟩ := HolSheaf.regAt_iff.mp hs
  obtain ⟨U,hx,h⟩ := TopSite.exists_open_forall hf.eventually
  have g : HolOn f U := h
  refine ((regOn_raw (ofFun f g.smoothOn)) hx).congr ?_
  filter_upwards [TopSite.eventually_mem hx,e] with _ hy he
  rw [raw_of_mem _ hy, ← he]
  exact (ofHolOs_holGerm hy g).symm

theorem stalkPull_ofHolOs {y : Y} (F : X → Y) (hF : HolAt F x) (e : F x = y) (a : HolOs y) :
    (stalkPull F hF.smoothAt e).f (ofHolOs y a) = ofHolOs x (HolOs.pull' F hF e a) := by
  subst y
  obtain ⟨V,hy,f,hf,rfl⟩ := exists_holGerm a
  obtain ⟨U,hx,h⟩ := TopSite.exists_open_forall
    (hF.eventually.and (hF.continuousAt.tendsto.eventually (TopSite.eventually_mem hy)))
  have g : HolOn F U := fun x h' => (h x h').1
  have m : MapsTo F U V := fun x h' => (h x h').2
  rw [ofHolOs_holGerm hy hf, stalkPull_germ hx hy g.smoothOn m, pull_ofFun,
    HolOs.pull'_holGerm _ _ _ (hf hy), ofHolOs_holGerm hx (hf.comp g m)]

/-! ## Chain rule -/

section

variable {ι : Type} [Fintype ι]

open HolRing (pd)

theorem d_ofFun_chain {u : ι → X → ℂ} (hu : ∀ i, SmoothOn (u i) U)
    {p : (ι → ℂ) → ℂ} (hp : ∀ x ∈ U, AnalyticAt ℂ p (fun i => u i x)) :
    d (ofFun (fun x => p (fun i => u i x))
      (fun x h => ((holAt_of_analyticAt (hp x h)).smoothAt.comp
        (regAt_pi.mpr (fun i => hu i h))))) =
    ∑ i, ofFun (fun x => pd i p (fun j => u j x))
      (fun x h => (holAt_of_analyticAt (HolRing.analyticAt_pd (hp x h) i)).smoothAt.comp
        (g := pd i p) (regAt_pi.mpr (fun j => hu j h))) * d (ofFun (u i) (hu i)) := by
  ext n q t h
  erw [eval_d_ofFun h]
  simp only [eval_sum, eval_mul, eval_d_ofFun h]
  have he (i : ι) := eval_ofFun
    (f := fun x => pd i p (fun j => u j x))
    (hf := fun x hx => (holAt_of_analyticAt (HolRing.analyticAt_pd (hp x hx) i)).smoothAt.comp
      (g := pd i p) (regAt_pi.mpr (fun j => hu j hx))) h
  simp_rw [he, ← Algebra.smul_def, ← map_smul]
  rw [← map_sum]
  apply congrArg Ext.ι
  have hd (i) : DifferentiableAt ℝ (u i ∘ q) t :=
    ((hu i h.mem).comp h.smoothAt).differentiableAt
  rw [show (fun x => p (fun i => u i x)) ∘ q = p ∘ (fun s i => (u i ∘ q) s) from rfl,
    ((hp _ h.mem).differentiableAt.hasFDerivAt.restrictScalars ℝ |>.comp t
      (hasFDerivAt_pi.mpr (fun i => (hd i).hasFDerivAt))).fderiv]
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    HolRing.fderiv_eq_sum_pd, sum_apply]
  rfl

theorem d_ofHolOs_op (v : ι → HolOs x) {p : (ι → ℂ) → ℂ}
    (hp : AnalyticAt ℂ p (HolRing.value ∘ v)) :
    (stalk x).d (ofHolOs x (HolRing.op p v)) =
      ∑ i, ofHolOs x (HolRing.op (pd i p) v) * (stalk x).d (ofHolOs x (v i)) := by
  let u := fun i => (v i).rep
  have hu : HolAt (fun y i => u i y) x := regAt_pi.mpr (fun _ => HolOs.holAt_rep _)
  have hp' : AnalyticAt ℂ p (fun i => u i x) := by
    simpa [u,Function.comp_def] using hp
  obtain ⟨U,hx,h⟩ := TopSite.exists_open_forall
    (hu.eventually.and (hu.continuousAt.tendsto.eventually hp'.eventually_analyticAt))
  have g (i) : HolOn (u i) U := fun y hy => regAt_pi.mp (h y hy).1 i
  have H (q : (ι → ℂ) → ℂ) (hq : ∀ y ∈ U, AnalyticAt ℂ q (fun i => u i y)) :
      ofHolOs x (HolRing.op q v) = germ hx (ofFun (fun y => q (fun i => u i y))
        (fun y hy => ((holAt_of_analyticAt (hq y hy)).comp (h y hy).1).smoothAt)) := by
    have hv : (fun i => holGerm x (u i)) = v := funext fun _ => HolOs.holGerm_rep _
    rw [← hv, op_holGerm (fun i => g i hx) _ (hq x hx)]
    exact ofHolOs_holGerm hx (fun y hy => (holAt_of_analyticAt (hq y hy)).comp (h y hy).1)
  rw [H p (fun y hy => (h y hy).2), ← germ_d,
    d_ofFun_chain (fun i => (g i).smoothOn) (fun y hy => (h y hy).2), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, germ_d, H _ (fun y hy => HolRing.analyticAt_pd (h y hy).2 i),
    ← ofHolOs_holGerm hx (g i)]
  simp [u]

end

/-! ## The CDGA map -/

abbrev _root_.OAI.NumberTheory.Transcendence.Analytic.holDiffStalk (x : X) :=
  Diff.hol (Prelog.units (HolOs x))

theorem holDiff_stalk : (holDiff X).stalk x = holDiffStalk x := rfl

@[expose] def ofHolBase (x : X) : HolOs x →+* (stalk x).deg0 :=
  (stalk x).toDeg0 (ofHolOs x).toRingHom ofHolOs_mem

private theorem ofHol_isMap (x : X) :
    (holDiffStalk x).IsMap (stalk x) (ofHolOs x).toRingHom
      (fun u => (stalk x).dlogUnit (Units.map (ofHolBase x) u)) := by
  refine Diff.units_isMap _ ofHolOs_mem ?_ (fun h => False.elim h) ?_
  · rintro z ⟨c,rfl⟩
    change (stalk x).d (ofHolOs x (algebraMap ℂ _ c)) = 0
    rw [AlgHom.commutes]
    exact ((shConst X).app x c).property
  · rintro _ _ v _ ⟨p,hp,rfl,rfl⟩
    exact d_ofHolOs_op v hp

/-- Stalk map from holomorphic to smooth forms. -/
def ofHol (x : X) : (holDiffStalk x).cdga.Hom (stalk x) :=
  (ofHol_isMap x).lift

theorem ofHol_of (a : HolOs x) :
    (ofHol x).f ((holDiffStalk x).of a) = ofHolOs x a :=
  (ofHol_isMap x).lift_of _

theorem ofHol_Dx (a : HolOs x) :
    (ofHol x).f ((holDiffStalk x).Dx a) = (stalk x).d (ofHolOs x a) :=
  (ofHol_isMap x).lift_Dx _

theorem ofHol_Dlog (u : (HolOs x)ˣ) :
    (ofHol x).f ((holDiffStalk x).Dlog u) = (stalk x).dlogUnit (Units.map (ofHolBase x) u) :=
  (ofHol_isMap x).lift_Dlog _

theorem ofHol_of_holGerm (hx : x ∈ U) (hf : HolOn f U) :
    (ofHol x).f ((holDiffStalk x).of (holGerm x f)) = germ hx (ofFun f hf.smoothOn) := by
  rw [ofHol_of, ofHolOs_holGerm hx hf]

theorem ofHol_Dx_holGerm (hx : x ∈ U) (hf : HolOn f U) :
    (ofHol x).f ((holDiffStalk x).Dx (holGerm x f)) = germ hx (d (ofFun f hf.smoothOn)) := by
  rw [ofHol_Dx, ofHolOs_holGerm hx hf, germ_d]

theorem ofHol_Dlog_holGerm (hx : x ∈ U) (hf : HolOn f U) (hn : ∀ z ∈ U, f z ≠ 0)
    {u : (HolOs x)ˣ} (hu : u.val = holGerm x f) :
    (ofHol x).f ((holDiffStalk x).Dlog u) = germ hx (dlog f hf.smoothOn hn) := by
  rw [ofHol_Dlog, CDGA.dlogUnit_eq_iff]
  change (stalk x).d (ofHolOs x u.val) = ofHolOs x u.val * _
  rw [hu, ofHolOs_holGerm hx hf, ← map_mul, mul_dlog, germ_d]

variable (X) in
/-- The map from holomorphic forms, on sheaves. -/
@[expose] def shOfHol : (holDiff X).cdga.Hom (sh X) where
  app := ofHol
  map := (holDiff X).map_of_units _ (by
    rw [Geom.pull_id]
    intro U s hs
    exact (map_ofHolOs hs).congr fun _ _ => (ofHol_of _).symm)

variable (X) in
theorem shOfHol_const :
    (DiffSh.hol_over (holLog X)).constMap.Maps (shConst X) (.id ℂ) (shOfHol X).arrow := by
  rw [CDGASh.ConstMap.maps_iff]
  intro x c
  apply Subtype.ext
  apply GA.Piece.ext
  change (ofHol x).f ((holDiffStalk x).of (algebraMap ℂ (HolOs x) c)) = _
  rw [ofHol_of, AlgHom.commutes]
  rfl

end Form

namespace PlotCat

open CategoryTheory

variable {X Y : PlotCat.{0} .hol}

theorem holForms_move_of (f : X ⟶ Y) (x : X) (a : HolOs (f x)) :
    ((holForms.move f).app x).f ((holDiffStalk (f x)).of a) =
    (holDiffStalk x).of (HolOs.pull f (f.regAt x) a) :=
  ((holDiffs.move f) x).map_of _

open Form in
theorem ofHol_natural (f : X ⟶ Y) (x : X) :
    (stalkPull f (f.regAt x).smoothAt rfl).comp (ofHol (f x)) =
      (ofHol x).comp ((holForms.move f).app x) := by
  refine Diff.units_hom_ext (holDiffStalk (f x)) fun a => ?_
  change (stalkPull f (f.regAt x).smoothAt rfl).f ((ofHol (f x)).f _) =
    (ofHol x).f (((holForms.move f).app x).f _)
  rw [ofHol_of, holForms_move_of, ofHol_of]
  exact stalkPull_ofHolOs f (f.regAt x) rfl a

/-- The comparison map. -/
@[expose] def holToSmooth : holForms.Hom (smoothForms .hol) :=
  CDGACoeffs.vertical (fun X => Form.shOfHol X) ofHol_natural

theorem holToSmooth_const :
    holConst.Maps (smoothConst .hol) (.id ℂ) holToSmooth.arrow :=
  CDGACoeffs.ConstMap.maps_iff.mpr fun X => Form.shOfHol_const X

end PlotCat
end OAI.NumberTheory.Transcendence.Analytic
