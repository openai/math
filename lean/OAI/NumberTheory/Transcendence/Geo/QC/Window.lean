module

public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
public import OAI.NumberTheory.Transcendence.Geo.QC.GAGA
public import OAI.NumberTheory.Transcendence.Geo.QC.Runge
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Windows for analytic comparison

To unify the absolute and disk cases we use an analytic window into
an affine base, with a scalar change realized using analytic sections
over this window. This also determines scalars on any analytic model
over the window. We reduce both GAGA goals to the case of a polydisk
window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


open AlgebraicGeometry CategoryTheory Analytic HolRing

namespace QC

variable {k A B : Type} [Field k] [CommRing A] [CommRing B]

/-- Base data: an affine scheme over k, a piece of the analytification,
and scalars on the piece. -/
structure Window (s : (Sp k).pt ℂ) (g : Sp A ⟶ Sp k) (σ : A →+* B) where
  target : Opens (g.An s)
  raw : B → (g.ASheaf s).Raw
  stalk (x) (hx : x ∈ target) : B →+* g.ASheaf s x
  stalk_eq (x) (hx : x ∈ target) (b : B) : stalk x hx b = raw b x
  reg (b) {x} (hx : x ∈ target) : (g.ASheaf s).RegAt x (raw b)
  comm (x) (hx : x ∈ target) (a : A) : raw (σ a) x = g.anRaw s (Sp.raw a) x

namespace Window

variable {s : (Sp k).pt ℂ} {g : Sp A ⟶ Sp k} {σ : A →+* B}
variable (W : Window s g σ)

def P (τ : Type) [Fintype τ] : Opens (τ → ℂ) := ⟨_, (Laurent.Box.polydisk τ).isOpen⟩

/-- The base piece is an open polydisk, with B its holomorphic functions.
Also assume the relevant smoothness and flatness. -/
structure Polydisk (τ : Type) [Fintype τ] where
  point : P τ → g.An s
  embedding : HolEmbedding point
  range : Set.range point = W.target
  scalars : B ≃+* HolFunc (P τ)
  scalars_eq (b : B) (p : P τ) : scalars b p = value (W.raw b (point p))
  smooth : Smooth g
  flat : σ.Flat

variable {X : Scheme.{0}} {π : X ⟶ Sp k} {f : X ⟶ Sp A}
variable {Y : Type} [TopologicalSpace Y]
variable (hf : f ≫ g = π) {R : RingSh.{0,0} (TopSite Y)}
variable {i : C(Y, π.An s)} (ρ : RingSh.Map (TopSite.map i) (π.ASheaf s) R)

/-- A model of the analytic space over the piece. -/
structure Model (hf : f ≫ g = π)
    (ρ : RingSh.Map (TopSite.map i) (π.ASheaf s) R) : Prop where
  emb : IsEmbedding i
  range : Set.range i = f.an hf ⁻¹' W.target
  bij (y) : Bijective (ρ y)

variable {hf} {ρ} {W}

namespace Model

variable (M : W.Model hf ρ)

include M in
lemma mem (y : Y) : f.an hf (i y) ∈ W.target := Set.ext_iff.mp M.range _ |>.mp ⟨y,rfl⟩

def beta : B →+* R.Sections :=
  RingSh.intoSections (fun y =>
    (ρ y).comp (((f.mapASheaf hf) (i y)).comp (W.stalk _ (M.mem y))))
    (fun b => by
      simp only [RingHom.comp_apply, W.stalk_eq]
      exact Sheets.global_of_regAt fun y => ρ.regAt ((f.mapASheaf hf).regAt (W.reg b (M.mem y))))

lemma beta_apply (b : B) (y : Y) (u : Unit) :
    M.beta b y u = ρ y ((f.mapASheaf hf).rawMap (W.raw b) (i y)) := by
  change ρ y ((f.mapASheaf hf) (i y) (W.stalk _ (M.mem y) b)) = _
  rw [W.stalk_eq]
  rfl

lemma liesOver : (ρ.topComp (π.anUnit s)).LiesOver σ f.spSections M.beta := by
  refine RingSh.Map.liesOver_of_stalk (fun y a => ?_)
  rw [M.beta_apply]
  change _ = ρ y ((f.mapASheaf hf) (i y) (W.raw (σ a) _))
  erw [W.comm _ (M.mem y)]
  exact congrArg (ρ y) (congrFun (f.mapASheaf_anRaw hf (Sp.raw a)).symm (i y))

abbrev Compares (M : W.Model hf ρ) : Prop :=
  Comp f σ (ρ.topComp (π.anUnit s)) M.beta

end Model

/-! ### Absolute case -/

def absolute (s : (Sp k).pt ℂ) : Window s (𝟙 _) s.toRingHom where
  target := ⊤
  raw c x := algebraMap ℂ _ c
  stalk _ _ := algebraMap ℂ _
  stalk_eq _ _ _ := rfl
  reg _ _ _ := RingSh.regAt_algebraMap _ _ _
  comm x _ a := by
    have := Scheme.Hom.anRaw_base (𝟙 (Sp k)) x (Sp.raw a)
    rw [Sp.eval_raw] at this
    simpa using this.symm

def absolutePolydisk (s : (Sp k).pt ℂ) : (absolute s).Polydisk Empty where
  point _ := ⟨s,Scheme.pt.pt_id s⟩
  embedding := ⟨fun x => ⟨regAt_const, fun _ => x, regAt_const,
    Eventually.of_forall fun _ => Subsingleton.elim ..⟩, .of_subsingleton _⟩
  range := Set.Subset.antisymm (fun _ _ => trivial)
    (fun x _ => ⟨⟨0,isEmptyElim⟩, Subtype.ext (x.prop.symm.trans (Scheme.pt.pt_id _))⟩)
  scalars := RingEquiv.ofBijective (algebraMap ℂ _) (by
    let z : P Empty := ⟨0,isEmptyElim⟩
    exact bijective_iff_has_inverse.mpr ⟨fun f => f z, fun _ => rfl,
      fun f => HolFunc.ext (fun p => congrArg f (Subsingleton.elim z p))⟩)
  scalars_eq _ _ := (value.commutes _).symm
  smooth := inferInstance
  flat := by
    let := s.toRingHom.toAlgebra
    exact (inferInstance : Module.Flat k ℂ)

lemma absoluteBeta (M : (absolute s).Model (Category.comp_id π) ρ) :
    M.beta = ρ.sections.comp (π.ASheaf s).holScalar := by
  ext c y
  rw [M.beta_apply]
  exact congrArg (ρ y) ((π.mapASheaf_isHol (Category.comp_id π) (i y)).commutes c)

/-! ### Disk -/

end Window

namespace IsDiskMap

variable {U : Opens ℂ} {s : (Sp k).pt ℂ} {g : k →+* A}
  {σ : A →+* HolFunc U} {t : A}

variable (h : IsDiskMap s.toRingHom g t σ)

lemma vmem (x) (hx : x ∈ Set.range h.parametrization) :
    value ((Sp.map g).anRaw s (Sp.raw t) x) ∈ U := by
  rw [Scheme.Hom.value_anRaw, Sp.eval_raw]
  exact (h.mem_range_parametrization x).mp hx

def window : Window s (Sp.map g) σ where
  target := ⟨_, h.isOpenEmbedding_parametrization.isOpen_range⟩
  raw b := (Sp.map g).anExpr s (fun v : Unit → ℂ => b.fn (v ())) (fun _ => Sp.raw t)
  stalk x hx := (HolFunc.holEval _ (h.vmem x hx)).toRingHom
  stalk_eq _ _ _ := rfl
  reg b x hx := (Sp.map g).regAt_anExpr (fun _ => Sp.regAt_raw t _)
    (b.analyticAt_fn_single _ (by simpa [Sp.eval_raw] using
      (h.mem_range_parametrization x).mp hx))
  comm x hx a := by
    let av := ((Sp.map g).anRaw s).comp Sp.raw
    have e : (HolFunc.holEval _ (h.vmem x hx)).toRingHom.comp σ =
        (Pi.evalRingHom _ x).comp av := by
      refine h.hom_ext (fun c => ?_) ?_
      · rw [RingHom.comp_apply, h.map_base, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.commutes]
        have E : (Sp.map g).rawMap (Sp.raw c) = Sp.raw (g c) := by
          simpa [Scheme.Hom.spCoord_def] using Scheme.Hom.spCoord_comp_map (𝟙 _) g c
        have := (Sp.map g).anRaw_base x (Sp.raw c)
        rw [E, Sp.eval_raw] at this
        exact this.symm
      · rw [RingHom.comp_apply, h.map_coord]
        exact HolFunc.holEval_X _ _
    exact DFunLike.congr_fun e a

lemma holEmbedding : HolEmbedding h.parametrization := by
  refine HolEmbedding.of_comp (g := fun x => x.val.toRingHom t)
    (fun x => (Sp.regAt_toRingHom_apply x.val t).comp regAt_subtype_val)
    h.holAt_parametrization ?_
  convert! HolEmbedding.subtype_val U.isOpen using 1
  exact funext h.coord_parametrization

include h in
lemma smoothMap : Smooth (Sp.map g) := by
  have := h.immersion
  have : Smooth (Sp.map (Polynomial.C (R := k))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (show Polynomial.C.Smooth from by
      rw [← Polynomial.algebraMap_eq, RingHom.smooth_algebraMap]
      exact {})
  have e : (Polynomial.eval₂RingHom g t).comp Polynomial.C = g := by ext; simp
  rw [← e, Sp.map_comp]
  infer_instance

lemma diskBeta {X : Scheme.{0}} {π : X ⟶ Sp k} {f : X ⟶ Sp A}
    {Y : Type} [TopologicalSpace Y] {i : C(Y, π.An s)}
    {R : RingSh.{0,0} (TopSite Y)} {hf : f ≫ Sp.map g = π}
    {ρ : RingSh.Map (TopSite.map i) (π.ASheaf s) R}
    (M : h.window.Model hf ρ)
    (hi : ∀ y, i y ∈ diskOpens π s f t U) :
    M.beta = diskSections ρ hi := by
  ext b y
  rw [M.beta_apply, diskSections_apply]
  exact congrArg (ρ y) (HolFunc.map_holEval b
    (ofIsHom _ (f.mapASheaf_isHol hf (i y))) _ _ (h.vmem _ (M.mem y))
      (value_anSections_mem (hi y)) (congrFun (f.mapASheaf_anRaw hf (Sp.raw t)) (i y)))

open Window

lemma hasPolydisk (hb : ∃ c r, 0 < r ∧ (U : Set ℂ) = Metric.ball c r) :
    Nonempty (h.window.Polydisk Unit) := by
  obtain ⟨c,r,hr,e⟩ := hb
  let a (z : Unit → ℂ) := c + (r:ℂ) * z ()
  let b (x : ℂ) (_ : Unit) := (x-c) / (r:ℂ)
  have rn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ha : Set.MapsTo a (P Unit) U := by
    rw [e]
    intro z hz
    have hz' : ‖z ()‖ < 1 := mem_ball_zero_iff.mp (hz ())
    simpa [Metric.mem_ball, dist_eq_norm, a, norm_mul, abs_of_pos hr] using
      mul_lt_mul_of_pos_left hz' hr
  have hb : Set.MapsTo b U (P Unit) := by
    rw [e]
    intro x hx i
    apply mem_ball_zero_iff.mpr
    simpa [b, norm_div, abs_of_pos hr, div_lt_one hr, dist_eq_norm] using Metric.mem_ball.mp hx
  have da : AnalyticOnNhd ℂ a (P Unit) := by
    apply ContDiff.analyticOnNhd
    unfold a
    fun_prop
  have db : AnalyticOnNhd ℂ b U := by
    apply ContDiff.analyticOnNhd
    unfold b
    fun_prop

  let e : P Unit ≃ U := {
    toFun := fun z => ⟨_,ha z.prop⟩
    invFun := fun x => ⟨_,hb x.prop⟩
    left_inv z := Subtype.ext (funext (fun _ => by
      change (c+_-c) / _ = _
      field_simp
      ring))
    right_inv x := Subtype.ext (by change c + _ * (_ / _) = _; field_simp; ring) }

  have he : HolEmbedding e :=
    HolEmbedding.of_comp (g := e.symm)
      (fun x => regAt_subtype.mpr ((holAt_of_analyticAt (db x x.prop)).comp regAt_subtype_val))
      (fun z => regAt_subtype.mpr ((holAt_of_analyticAt (da z z.prop)).comp regAt_subtype_val))
      (by rw [Equiv.symm_comp_self]; exact .id)

  refine ⟨⟨_, h.holEmbedding.comp he, ?_, RingEquiv.ofRingHom
    (HolFunc.pull a da ha).toRingHom (HolFunc.pull b db hb).toRingHom
    (RingHom.ext fun f => HolFunc.ext (fun p => congrArg f (e.left_inv p)))
    (RingHom.ext fun f => HolFunc.ext (fun x => congrArg f (e.right_inv x))),
    ?_, h.smoothMap, h.flat⟩⟩
  · rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    rfl
  intro f p
  let x := h.parametrization (e p)
  refine Eq.trans ?_ (HolFunc.value_holEval f _ (h.vmem x ⟨_,rfl⟩)).symm
  change f (e p) = f _
  exact congrArg f (Subtype.ext (by
    simp only [Scheme.Hom.value_anRaw, Sp.eval_raw]
    exact (h.coord_parametrization _).symm))

end IsDiskMap

theorem gaga_of_polydisk
    (h : ∀ {k A B τ : Type} [Field k] [CommRing A] [CommRing B] [Fintype τ]
      {s : (Sp k).pt ℂ} {g : Sp A ⟶ Sp k} {σ : A →+* B} {W : Window s g σ},
      W.Polydisk τ →
      ∀ {X : Scheme.{0}} {π : X ⟶ Sp k} {f : X ⟶ Sp A} [IsProjective f] {hf : f ≫ g = π}
        {Y : Type} [TopologicalSpace Y] {i : C(Y, π.An s)}
        {R : RingSh.{0,0} (TopSite Y)}
        {ρ : RingSh.Map (TopSite.map i) (π.ASheaf s) R}
        (M : W.Model hf ρ), M.Compares) :
    GAGA where
  absolute {k _ X π _ s Y _ R i} ρ he hr hb := by
    have M : (Window.absolute s).Model (Category.comp_id π) ρ :=
      ⟨he, hr.range_eq, hb⟩
    rw [← Window.absoluteBeta M]
    exact h (Window.absolutePolydisk s) M
  disk hd ball hf ρ he hr hb := by
    obtain ⟨p⟩ := hd.hasPolydisk ball
    have M : hd.window.Model hf ρ :=
      ⟨he, hr.trans (Set.ext (hd.mem_diskOpens_parametrization hf)), hb⟩
    rw [← hd.diskBeta M]
    exact h p M

end QC
end OAI.NumberTheory.Transcendence
