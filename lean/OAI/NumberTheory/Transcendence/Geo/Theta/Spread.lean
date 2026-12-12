module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Marking
public import OAI.NumberTheory.Transcendence.Geo.Theta.Arithmetic
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.DomainAPI
import OAI.NumberTheory.Transcendence.Geo.Theta.Descent
import OAI.NumberTheory.Transcendence.Geo.Theta.Local
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Variation of theta models

Putting together algebraicity of the theta-ratio germs, smooth models
for these germs, and algebraization of the varying tori.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Analytic Filter Topology

namespace AlgebraicGeometry

/-- Rational points dense, even requiring specialization from the given point. -/
public lemma SFT.exists_rat_specialization {k : Type} [Field k] [IsAlgClosed k]
    {X : SchFT k} {s : (Sp k).pt ℂ} (x : X.pt s) {U : Set (X.pt s)} (h : U ∈ 𝓝 x) :
    ∃ p : X.ratPt, X.ratMap s p ∈ U ∧ x.val.support ⤳ (X.ratMap s p).val.support := by
  let f := x.val.hom
  have : IsSFT f.imageι := {}
  let Y : SchFT k := ⟨_, f.imageι ≫ X.π⟩
  let i : Y ⟶ X := ⟨f.imageι,rfl⟩
  have hx : x ∈ Set.range i.pt :=
    ⟨⟨⟨f.toImage⟩, Scheme.pt.ext
      ((f.toImage_imageι_assoc _).trans (congrArg Scheme.pt.hom x.property))⟩,
      Subtype.ext (Scheme.pt.ext f.toImage_imageι)⟩
  obtain ⟨y,hy⟩ := hx
  have hc : Tendsto i.pt (𝓝 y) (𝓝 x) := by rw [← hy]; exact (i.hom.continuous_an i.over).continuousAt
  obtain ⟨_,hp,p,rfl⟩ := mem_closure_iff_nhds.mp (Y.denseRange_ratMap s y) _ (hc h)
  refine ⟨i.pt p, ?_⟩
  rw [← pt_ratMap s i]
  refine ⟨hp, specializes_iff_mem_closure.mpr ?_⟩
  have : QuasiCompact f := by infer_instance
  have he : Set.range f = {x.val.support} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨_,rfl⟩)
    rintro _ ⟨a,rfl⟩
    exact congrArg f (Subsingleton.elim ..)
  rw [← he, ← f.support_ker, ← f.ker.range_subschemeι]
  exact ⟨(Y.ratMap s p).val.support, rfl⟩

/-- A regular function retaining a scalar value under specialization. -/
public lemma SFT.eval_specialize {k K : Type} [CommRing k] [Field K]
    {X : SchFT k} {s : (Sp k).pt K} {x y : X.pt s} (h : x.val.support ⤳ y.val.support)
    {f : X.X.Raw} (hf : X.X.RegAt y.val.support f)
    (hv : x.val.eval f ∈ Set.range s.toRingHom) :
    y.val.eval f = x.val.eval f := by
  obtain ⟨a,ha⟩ := hv
  let g := f - X.π.spCoord a
  have hg : X.X.RegAt y.val.support g := hf.sub (X.π.regAt_spCoord ..)
  have eq (z : X.pt s) : z.val.eval g = z.val.eval f - x.val.eval f := by simp [g,z.property,ha]
  rw [← sub_eq_zero, ← eq]
  by_contra hn
  have hi := isUnit_iff_ne_zero.mpr hn
  rw [Scheme.pt.eval_def, isUnit_map_iff, ← hg.mem_unitOpen] at hi
  have : IsUnit (x.val.eval g) := by
    rw [Scheme.pt.eval_def,isUnit_map_iff]
    exact Scheme.isUnit_of_mem_unitOpen (h.mem_open (X.X.unitOpen g).isOpen hi)
  simp [eq] at this

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Theta

open Exponential.Siegel
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {S : Set (Mat g)} {t : Mat g}
variable {P : Power g} {a : TChar g}

/-- Spread of the theta data. -/
structure Spread (c : Chart S t P.den) (a : TChar g) where
  B : SchFT qbar
  smooth : Smooth B.π
  affine : IsAffine B.X
  connected : ConnectedSpace (B.pt qc)
  p : B.pt qc
  y : B.pt qc → Fin c.d → ℂ
  center : y p = c.y t
  cont : Continuous y
  regular (i) : ∃ f : B.X.Raw, (∀ x, B.X.RegAt x f) ∧ (∀ x, y x i = x.val.eval f)
  sweep (h : IsArithmetic t) (V : Set (B.pt qc)) (ho : IsOpen V) (hn : V.Nonempty) :
    (interior (y '' V)).Nonempty
  ratio : B.X.Raw
  eq : ∀ᶠ x in 𝓝 p, x.val.eval ratio = c.ratio a (y x)
  E : B.X.pt ℂ → Mat g → Prop
  model : P.FamilyModel E
  mem : ∀ᶠ x in 𝓝 p, E x.val (c.param (y x))

lemma Chart.germ_ratio {b : TChar g} (c : Chart S t b) (a : TChar g) :
    Smoothing.Germ qbar (c.y t) (c.ratio a) :=
  ⟨c.analytic_ratio _, c.alg_ratio _⟩

lemma spread [SmoothChow] [ParamSmooth] [PropagateConnected]
    (c : Chart S t P.den) (a : TChar g)
    (hP : ∀ᶠ z in 𝓝 t, IsSiegel z → P.Good z) :
    Nonempty (Spread c a) := by
  classical
  have : Countable qbar := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar).trans (by simp))
  obtain ⟨K,hK⟩ := (hP.self_of_nhds (c.siegel _ c.mem)).kit
  -- option labels the extra ratio
  let χ : Option (K.need × P.K) → TChar g :=
    Option.elim' a (fun p => p.2.val + char p.1)
  obtain ⟨R,_,l,y,r,o,hl,ho,hval,hsw⟩ :=
    Smoothing.local_model _ _ (fun i => c.germ_ratio (χ i))
  have : Smooth (Sp.map l) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr hl
  let Y (z : (Sp.map l).An qc) := z.val.toRingHom ∘ y
  change Y o = _ at ho
  have hy z : HolAt Y z := regAt_pi.mpr fun i =>
    (Sp.regAt_toRingHom_apply _ (y i)).comp regAt_subtype_val
  have ht : Tendsto Y (𝓝 o) (𝓝 (c.y t)) := by rw [← ho]; exact (hy o).continuousAt
  let v x (i : P.K) :=
    if hx : x ∈ K.need then
      (l ⟨_, charFactor_mem x i⟩ * r (some (⟨x,hx⟩, i))) ^ P.d
    else 0
  let τ := c.param ∘ Y
  have eq : τ o = K.t := by rw [show τ o = _ from congrArg c.param ho, c.center, hK]
  let I : P.Input (Sp.map l) qc := ⟨K,v,o,τ,eq,by
      have : HolAt (fun z i j => c.param z i j) (Y o) := by
        rw [ho]
        apply holAt_iff.mpr
        exact c.analytic
      exact this.comp (hy o), by
      apply K.matches_eventually (h := ?_)
      · rw [hK]
        exact c.tendsto.comp ht
      filter_upwards [ht.eventually (c.tendsto.eventually hP), ht.eventually c.left, hval]
        with z hz hz' hv
      refine ⟨hz (c.siegel _ hz'.1), fun x hx => funext fun i => ?_⟩
      have hb b : z.val.toRingHom (l b) = b := by
        have e := congrArg Scheme.pt.toRingHom z.property
        rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at e
        exact DFunLike.congr_fun e b
      simp only [Function.comp_apply, v, dite_eq_left hx, map_pow, map_mul, hb, hv]
      rfl⟩
  obtain ⟨B,j,p,hsm,ha,hc,hj,e,hp,⟨N⟩⟩ := I.family
  let φ : B.pt qc → (Sp.map l).An qc := j.an e
  have ec : φ p = o := Subtype.ext hp
  have et : Tendsto φ (𝓝 p) (𝓝 o) := by rw [← ec]; exact (j.continuous_an e).continuousAt
  refine ⟨B,hsm,ha,hc,p,Y ∘ φ,(congrArg Y ec).trans ho,
    (continuous_iff_continuousAt.mpr fun z => (hy z).continuousAt).comp (j.continuous_an e),
    fun i => ⟨j.spCoord (y i),fun x => j.regAt_spCoord ..,fun x => (j.eval_spCoord ..).symm⟩,?_,
    j.spCoord (r none),?_,_,N,?_⟩
  · intro ht V ho hn
    rw [Set.image_comp]
    exact hsw (fun i => ⟨⟨_,c.arithmetic t ht i⟩,rfl⟩)
      _ ((j.isOpenMap_an e) V ho) (hn.image φ)
  · filter_upwards [et.eventually hval] with x hx
    exact (j.eval_spCoord ..).trans (hx none)
  · exact (et.eventually I.match_nhds).mono fun x hx => ⟨x.property,hx⟩

public theorem LiftRatio.assemblyStep [SmoothChow] [ParamSmooth] [PropagateConnected]
    [AGp.ExpTheory] [FullThetaUniform] : LiftRatio where
  lift {g t} h a b hne := by
    obtain ⟨P',_,hP'⟩ := Power.exists_good h ∅
    let P := { P' with den := b }
    have hP : ∀ᶠ z in 𝓝 t, IsSiegel z → P.Good z := by
      filter_upwards [hP',(h.analyticAt_θ₀ b).continuousAt.eventually_ne hne]
        with z hp hn hz using ⟨(hp hz).1,hn⟩
    obtain ⟨c⟩ := Chart.full h (b := P.den) hne
    obtain ⟨s⟩ := spread c a hP
    refine ⟨s.B,s.model.A,s.p,c.param ∘ s.y,s.ratio,s.model.av,
      (congrArg c.param s.center).trans c.center,?_⟩
    filter_upwards [s.eq,s.mem] with x he hx
    obtain ⟨m,_,hm,_⟩ := s.model.exists_mark hx
    exact ⟨(s.model.good hx).siegel,he,m,hm⟩

lemma Spread.rational {c : Chart S t P.den} (s : Spread c a)
    {V : Set (s.B.pt qc)} {x} (hx : V ∈ 𝓝 x)
    (ha : ∀ i, s.y x i ∈ qbar) :
    ∃ z : s.B.pt qq, qlift z ∈ V ∧ s.y (qlift z) = s.y x := by
  obtain ⟨z,hz,h⟩ := SFT.exists_rat_specialization x hx
  rw [SFT.ratMap_sp] at hz h
  refine ⟨z,hz,funext fun i => ?_⟩
  obtain ⟨f,hf,he⟩ := s.regular i
  rw [he,he]
  apply SFT.eval_specialize h (hf _)
  rw [← he, qc, Sp.toRingHom_pt]
  exact ⟨⟨_,ha _⟩,rfl⟩

lemma Spread.family [AGp.ExpTheory] {D : Loc g} {c : Chart (loc D) t P.den}
    (s : Spread c a) (ha : IsArithmetic t) :
    Nonempty (FamilyData D t) := by
  obtain ⟨R,hR,hRt,hR'⟩ := mem_nhdsWithin.mp c.right
  let τ := c.param ∘ s.y
  have ht : Tendsto s.y (𝓝 s.p) (𝓝 (c.y t)) := by rw [← s.center]; exact s.cont.continuousAt
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp (show
      ∀ᶠ x in 𝓝 s.p, s.E x.val (τ x) ∧ τ x ∈ loc D ∩ R ∧ ContinuousAt τ x ∧
        ContinuousAt c.y (τ x) ∧ c.y (τ x) = s.y x by
    filter_upwards [s.mem, ht.eventually c.left, ht.eventually c.eventually_ne,
      ht.eventually c.analytic.eventually_analyticAt,
      (c.tendsto.comp ht).eventually (hR.eventually_mem hRt)] with x e hl hn hc hr
    exact ⟨e,⟨hl.1,hr⟩,hc.continuousAt.comp s.cont.continuousAt,c.cont _ hl.1 hn,hl.2⟩)
  obtain ⟨p,hpu,hpy⟩ := s.rational (ho.mem_nhds hp) (by rw [s.center]; exact c.arithmetic t ha)
  have := s.affine
  have := s.smooth
  have := s.connected
  refine s.model.family s.B p τ ho hpu
    (fun x hx => (hU hx).2.2.1.continuousWithinAt)
    ((congrArg c.param (hpy.trans s.center)).trans c.center)
    (fun x hx => (hU hx).2.1.1) (fun x hx => (hU hx).1) ?_
  intro V hV
  obtain ⟨J,hJ,hJo,hpJ⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hpu) hV)
  obtain ⟨y,hy⟩ := s.sweep ha J hJo ⟨_,hpJ⟩
  obtain ⟨x,hx,rfl⟩ := interior_subset hy
  obtain ⟨-,⟨hxD,hxR⟩,-,hxc,hxe⟩ := hU (hJ hx).1
  obtain ⟨W,hW,hWo,hxW⟩ := mem_nhds_iff.mp (inter_mem (hR.mem_nhds hxR)
    (hxc (mem_interior_iff_mem_nhds.mp (by rw [hxe]; exact hy))))
  refine ⟨W,hWo,⟨_,hxD,hxW⟩,?_⟩
  rintro z ⟨hzD,hzW⟩ hz
  obtain ⟨hr,u,hu,he⟩ := hW hzW
  obtain ⟨p',hp',hp'y⟩ := s.rational (hJo.mem_nhds hu) (by rw [he]; exact c.arithmetic z hz)
  exact ⟨p',hJ hp', (congrArg c.param (hp'y.trans he)).trans (hR' ⟨hr,hzD⟩)⟩

public theorem Family.assemblyStep [AGp.ExpTheory] [SmoothChow] [ParamSmooth]
    [PropagateConnected] [SliceThetaUniform] [CMDensity] [CMArithmetic] : Family where
  exists_family D t h ha := by
    obtain ⟨P,_,hP⟩ := Power.exists_good h.1 ∅
    obtain ⟨c⟩ := Chart.slice D h (hP.self_of_nhds h.1).2
    obtain ⟨s⟩ := spread c P.den hP
    exact s.family ha

end OAI.NumberTheory.Transcendence.Theta
