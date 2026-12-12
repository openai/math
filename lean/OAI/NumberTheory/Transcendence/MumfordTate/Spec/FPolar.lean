module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FTrip
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.Geo.Kahler.ProjectiveChange
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPure
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open AlgebraicGeometry Cell Curves Betti CategoryTheory Module Matrix Groups

local notation "Ipt" => Sp.pt (RingHom.id ℂ)

variable {r : ℕ}

open PSpace Function

/-! ## The projective class extends over probes -/

namespace Study
variable {c : Chart r} (S : Study c) {x y : c.U}

abbrev Space (x) := (S.Y x).pt Ipt

variable {ι : Type} [Finite ι] (j : S.X.X ⟶ PSpace ι)

def embed (x) := relLift (S.Y x) ((S.cart x).hom ≫ j)

lemma closed_embed (hj : IsClosedImmersion (relLift S.X j).hom) (x) :
    IsClosedImmersion (S.embed j x).hom :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (relCart_comm_relLift (S.cart x) j).pb hj

lemma continuous_lift : Continuous (relPtLift Ipt (ι := ι)) := by
  apply Continuous.subtype_mk
  apply (rel_pb ι _).isEmbedding_pt.continuous_iff.mpr
  apply Continuous.prodMk
  · simp; exact continuous_const
  · simp; exact continuous_id

variable (w : cohom ℚ ((rel ι _).pt Ipt) 2)

def hyper (x) : cohom ℚ (S.Space x) 2 := pullH ℚ ((S.embed j x).an Ipt) 2 w

section Sample

variable {T : Type} [TopologicalSpace T] (f : C(T,c.U))

abbrev Probe := (SFT.anProbe (c.base.comp f)).obj S.X

variable (t : T) (h : f t = x)

def here : C(S.X.pt (c.base x), S.Probe f) :=
  ((SpaceOver.ev (c.base.comp f) t (congrArg c.base h)).app ((SFT.anOver _).obj S.X)).hom

def inclusion : C(S.Space x, S.Probe f) :=
  (S.here f t h).comp ((S.cart x).an (point x))

lemma single_sample (R : Type) [CommRing R] (i : ℤ) (v) :
    singleB Ipt R i (S.Y x) (S.sample R i f t h v) =
      pullH R (S.inclusion f t h) i
        (singleS (SFT.anProbe (c.base.comp f)) R i S.X v) := by
  rw [sample, LinearMap.comp_apply, LinearEquiv.coe_coe, loc, Along.IsCart.pullBEquiv_apply,
      localize, Along.singleB_pullB_cart, inclusion, pullH_comp_apply]
  exact congrArg (pullH R ((S.cart x).an (point x)) i)
    (singleS_natS _ R ((SFT.anOver _).whiskerLeft
      (SpaceOver.ev (c.base.comp f) t (congrArg c.base h))) v)

def ambient : C(S.Probe f, (rel ι _).pt Ipt) := by
  have hv : Continuous (fun z : S.Probe f => z.val) := continuous_subtype_val
  exact ⟨fun z => relPtLift Ipt (j.pt z.val.1),
    continuous_lift.comp (j.continuous_pt.comp hv.fst)⟩

lemma ambient_inclusion :
    (S.ambient j f).comp (S.inclusion f t h) = (S.embed j x).an Ipt := by
  refine ContinuousMap.ext (fun z => relPt_injective ?_)
  change relPt (relPtLift Ipt (j.pt ((S.cart x).hom.pt z.val))) =
    relPt ((relLift _ ((S.cart x).hom ≫ j)).pt z)
  rw [relPt_lift, relPt_relLift, Scheme.pt.pt_comp]

variable [StiffGeometry] [CompactSpace T] [T2Space T]

def onto (co : Collapses t) : CupIso (S.Probe f) (S.Space x) :=
  .pull (S.inclusion f t h) fun R _ i => by
    rw [← Bijective.of_comp_iff _
        (singleS (SFT.anProbe (c.base.comp f)) R i S.X).bijective,
      Function.comp_def,
      ← show singleB Ipt R i (S.Y x) ∘ S.sample R i f t h = _ from
        funext (S.single_sample f t h R i)]
    exact (singleB _ _ _ _).bijective.comp (S.bijective_sample R i f t co h)

lemma onto_hyper (co : Collapses t) :
    (S.onto f t h co).map ℚ 2 (pullH ℚ (S.ambient j f) 2 w) = S.hyper j w x := by
  rw [hyper, ← S.ambient_inclusion j f t h, pullH_comp_apply]; rfl

end Sample

/-! ## The form computed in different fibers -/

variable [StiffGeometry]

lemma cup_trip (p : πpath x y) :
    ∃ e : CupIso (S.Space x) (S.Space y),
      e.map ℚ 2 (S.hyper j w x) = S.hyper j w y ∧
      ∀ i v, singleB Ipt ℚ i (S.Y y) (S.trip ℚ i p v) =
        e.map ℚ i (singleB Ipt ℚ i (S.Y x) v) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  refine ⟨(S.onto p.toContinuousMap 0 p.source (.interval _)).symm.trans
      (S.onto p.toContinuousMap 1 p.target (.interval _)), ?_, ?_⟩
  · rw [CupIso.trans_apply, ← S.onto_hyper j w p.toContinuousMap 0 p.source (.interval _),
      CupIso.symm_map, LinearEquiv.symm_apply_apply, onto_hyper]
  intro i v
  obtain ⟨v,rfl⟩ := (S.bijective_sample ℚ i p.toContinuousMap 0 (.interval _) p.source).2 v
  rw [sample_trip _ _ _ _ (.id _) (t := 0) (t' := 1) rfl rfl p.source p.target p (fun _ => rfl),
      CupIso.trans_apply, CupIso.symm_map]
  let u := singleS _ ℚ i S.X v
  rw [show singleB _ _ _ (S.Y x) _ = (S.onto p.toContinuousMap 0 p.source (.interval _)).map ℚ i u
      from S.single_sample _ 0 _ _ _ v, LinearEquiv.symm_apply_apply]
  exact S.single_sample ..

variable [ArchTateTheory]

local notation "hodge" => hodgeGauge (RingHom.id ℂ)
local notation "tate" => GSys.tate (RingHom.id ℂ)

/-- Uniform polarizing datum. -/
structure Datum where
  ι : Type
  [finite : Finite ι]
  d : ℕ
  map : S.X.X ⟶ PSpace ι
  class' : cohom ℚ ((rel ι _).pt Ipt) 2
  pos (x : c.U) :
    Polarizing d (S.hyper map class' x) (fun i => (hodge weilParam).ordinary (S.Y x) i)

attribute [instance] Datum.finite

omit [StiffGeometry] in
lemma hasDatum [HodgePolar] : Nonempty S.Datum := by
  have := S.good.projective
  have := S.good.smooth
  obtain ⟨ι,_,j,hj⟩ := IsProjective.embedding (f := S.X.π)
  obtain ⟨w,hw⟩ := (HodgePolar.polarizes (.id ℂ)).projective ι
  obtain ⟨d,hd⟩ := S.good.dim
  refine ⟨ι,d,j,w,fun x => hw _ _ _ (S.smooth x) (fun y => ?_) (S.closed_embed j hj x)⟩
  exact (Scheme.Hom.rdim_baseChange (S.cart x).pb y).trans (hd _)

namespace Datum
variable {S} (D : S.Datum) (i : ℤ)

def form (x) : LinearMap.BilinForm ℚ ((S.fiber x).HB Ipt ℚ i) :=
  let s := (singleB Ipt ℚ i (S.Y x)).toLinearMap
  LinearMap.BilinForm.comp ((D.pos x).form i) s s

lemma form_trip (p : πpath x y) (a b) :
    D.form i y (S.trip ℚ i p a) (S.trip ℚ i p b) = D.form i x a b := by
  obtain ⟨e,he,h⟩ := S.cup_trip D.map D.class' p
  rw [form, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, h, h,
    e.similitude (D.pos x) (D.pos y) one_ne_zero (by rw [one_smul]; exact he),
    _root_.one_zpow, one_mul]; rfl

variable {i} {n : Type} [DecidableEq n] [Fintype n] (M : S.Mark i n)

def Q := LinearMap.BilinForm.toMatrix M.b (D.form i c.a)
def B := (D.Q M).map (algebraMap ℚ ℂ)

lemma isom (δ : πpath c.a c.a) :
    (M.loop δ).valᵀ * D.B M * (M.loop δ).val = D.B M := by
  let f := (S.trip ℚ i δ).toLinearMap
  have e : (D.form i c.a).comp f f = D.form i c.a :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => D.form_trip i δ _ _
  have h := congrArg (LinearMap.BilinForm.toMatrix M.b) e
  rw [LinearMap.BilinForm.toMatrix_comp M.b] at h
  have hm : (M.loop δ).val =
      (LinearMap.toMatrix M.b M.b f).map (algebraMap ℚ ℂ) := rfl
  rw [hm, ← transpose_map, B, Q, ← Matrix.map_mul, ← Matrix.map_mul, h]

variable (p : πpath c.a x)

lemma B_eq :
    D.B M = LinearMap.BilinForm.toMatrix (ordinaryBasis (S.Y x) _ _ (M.basis p))
      ((D.pos x).formC i) := by
  ext j k
  rw [LinearMap.BilinForm.toMatrix_apply, ordinaryBasis_apply, ordinaryBasis_apply,
    Polarizing.formC_extend, Mark.basis_apply, Mark.basis_apply]
  rw [B, Matrix.map_apply, Q, LinearMap.BilinForm.toMatrix_apply,
      ← D.form_trip i p]; rfl

lemma sys_eq : M.sys p =
    ((S.fiber x).gsys _ _ (M.basis p)).restrict ⊤ hodge :=
  RSys.ext rfl (funext fun t => ((M.frame p).gl_hodgeGauge t).symm)

omit [StiffGeometry] in
lemma line_eq (i : ℤ) : View.line i = ((tate).linePow (-i)).restrict ⊤ hodge := by
  apply RSys.ext
  · rw [RSys.restrict_P, RSys.linePow_P, GSys.tate, GSys.lefschetz, RSys.dual_P,
      gsys_P, map_one, _root_.one_zpow]; rfl
  · funext t
    change gl1.symm _ = ((tate).T (hodge t)) ^ (-i)
    apply gl1.injective
    rw [gl1.apply_symm_apply, map_zpow, gauge_tateAction t, _root_.zpow_neg,
      _root_.inv_zpow, inv_inv]

variable [HodgePolar] [Geo.Mixed]

lemma polar : M.Polar (D.B M) where
  wt {x} p :=
    have := S.smooth x
    have := S.projective x
    (M.frame p).arch_pureWeight ⊤
  polarization {x} p := by
    rw [sys_eq, line_eq, D.B_eq M p]
    have h := ((HodgePolar.polarizes (.id ℂ)).polar _ _ (D.pos x) i).isPolarization (M.basis p)
    exact ⟨h.isHom.restrict le_rfl hodge, h.posDef⟩
  isom := D.isom M

end Datum

public lemma Mark.polar [HodgePolar] [Geo.Mixed] {S : Study c}
    {n : Type} [DecidableEq n] [Fintype n] {i : ℤ} (M : S.Mark i n) :
    ∃ B, M.Polar B :=
  ⟨_, S.hasDatum.some.polar M⟩

end Study
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
