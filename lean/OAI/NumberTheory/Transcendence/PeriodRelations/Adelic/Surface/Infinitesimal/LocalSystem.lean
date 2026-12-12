module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Transversality
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.SurfacePeriods
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Degrees

import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Lattice
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated

import OAI.NumberTheory.Transcendence.Groups.Affine.Units

/-! # Local system and period coordinates on equation space -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal

open AlgebraicGeometry MumfordTate H CI Function Betti Filter Topology Module

variable {n : Deg} {s t : n.Space}

namespace Window
variable (W : ArchWindow n.fmt)
@[expose] public def V : Set n.Space := n.eqn ⁻¹' W.U

def pair : C(W.Total, n.Space × n.PP.pt idC) :=
  ⟨fun z => (n.eqn.symm z.val.2.val, W.ambient z),
    (n.eqn.symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val.snd)).prodMk W.ambient.continuous⟩

lemma pair_incl (hs : s ∈ V W) (x) :
    pair W (W.inclusion hs x) = (s, (n.eqn s).ι.an idC x) :=
  Prod.ext (n.eqn.symm_apply_apply _) (DFunLike.congr_fun (W.ambient_inclusion hs) x)

lemma cover (z : W.Total) : ∃ s, ∃ hs : s ∈ V W, ∃ x, W.inclusion hs x = z := by
  obtain ⟨⟨y,g,hg⟩,eq⟩ := z
  obtain ⟨s,rfl⟩ := n.eqn.surjective g
  obtain ⟨x,h⟩ := ((W.cart hg).ptHomeo (W.pt hg)).surjective ⟨y,eq⟩
  exact ⟨s,hg,x,Subtype.ext (Prod.ext (congrArg Subtype.val h) rfl)⟩

lemma pair_mem (z : W.Total) : pair W z ∈ n.incidence (V W) := by
  obtain ⟨s,m,x,rfl⟩ := cover W z
  rw [pair_incl]
  exact ⟨m,x,rfl⟩

def toInc : C(W.Total, n.incidence (V W)) :=
  ⟨fun z => ⟨pair W z, pair_mem W z⟩,(pair W).continuous.subtype_mk _⟩

lemma incl (hs : s ∈ V W) :
    (toInc W).comp (W.inclusion hs) = n.inclusion (V W) s hs :=
  ContinuousMap.ext fun x => Subtype.ext (pair_incl W hs x)

lemma homeo : IsHomeomorph (toInc W) := by
  have h : Bijective (toInc W) := by
    constructor
    · intro x y e
      obtain ⟨s,m,a,rfl⟩ := cover W x
      obtain ⟨t,k,b,rfl⟩ := cover W y
      have d : pair W _ = pair W _ := congrArg Subtype.val e
      rw [pair_incl,pair_incl,Prod.mk.injEq] at d
      obtain ⟨rfl,d⟩ := d
      rw [((n.eqn s).ι.isEmbedding_an _).injective d]
    · rintro ⟨⟨s,y⟩,h,x,e⟩
      dsimp only at h x e
      exact ⟨_,Subtype.ext ((pair_incl W h x).trans (Prod.ext rfl e))⟩
  have := W.F.proper
  have : CompactSpace W.Total := by
    refine isCompact_iff_compactSpace.mp ?_
    have c := (W.F.X.π.isProperMap_pt.prodMap isProperMap_id).isCompact_preimage
      (isCompact_range (W.probe.continuous.prodMk continuous_id))
    refine (?_ : _ = _).mpr c
    congr 1
    ext ⟨x,y⟩
    change (_ = W.probe y) ↔ ∃ z, (W.probe z, z) = (_, y)
    simp only [Prod.mk.injEq, exists_eq_right]
    exact eq_comm
  have : T2Space (n.PP.pt idC) := n.PP.π.t2Space_an _
  exact isHomeomorph_iff_continuous_bijective.mpr ⟨(toInc W).continuous,h⟩

variable [LocalKit]

public lemma bij (hs : s ∈ V W) (R : Type) [CommRing R] (i : ℤ) :
    Bijective (pullH R (n.inclusion (V W) s hs) i) := by
  rw [← incl,pullH_comp]
  exact ((W.onto hs).map R i).bijective.comp (pullH_bijective _ _ (homeo W) i)

public lemma parallel (hs : s ∈ V W) (ht : t ∈ V W)
    {R : Type} [CommRing R] {i : ℤ} (ξ) :
    (W.between hs ht).map R i (pullH R (n.inclusion (V W) s hs) i ξ) =
      pullH R (n.inclusion (V W) t ht) i ξ := by
  rw [← incl,← incl,pullH_comp_apply,pullH_comp_apply]
  exact W.between_onto ..

end Window

open Window
variable [LocalKit]

public lemma cofinal (hs : n.Good s) (U) (hU : U ∈ 𝓝 s) :
    ∃ T : ArchWindow n.fmt, V T ∈ 𝓝 s ∧ V T ⊆ U := by
  obtain ⟨W,h⟩ := exists_window hs
  have nh : n.eqn.symm ⁻¹' U ∈ 𝓝 (n.eqn s) :=
    n.eqn.symm.continuous.continuousAt (by simpa using hU)
  obtain ⟨r,pos,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem h nh)
  let T : ArchWindow n.fmt := ⟨W.F,W.cont,_,isCompact_closedBall ..,
    Collapses.convex (convex_closedBall ..),fun m => W.good (b m).1⟩
  refine ⟨T,n.eqn.continuous.continuousAt (Metric.closedBall_mem_nhds _ pos),?_⟩
  intro x m; simpa using (b m).2

lemma neighborhoods (hs : n.Good s) (U) (hU : U ∈ 𝓝 s) :
    ∃ V ∈ 𝓝 s, V ⊆ U ∧ ∀ t (ht : t ∈ V),
      Bijective (pullH ℂ (n.inclusion V t ht) 2) := by
  obtain ⟨T,m,l⟩ := cofinal hs U hU
  exact ⟨V T,m,l,fun _ ht => bij T ht ℂ 2⟩

variable {x y : n.Sec} {U V : Set n.Space}

omit [LocalKit] in
lemma restrict (le : V ⊆ U) (ξ) :
    ∃ η, ∀ t (ht : t ∈ V), pullH ℂ (n.inclusion V t ht) 2 η =
      pullH ℂ (n.inclusion U t (le ht)) 2 ξ := by
  let j : C(n.incidence V,n.incidence U) :=
    ⟨fun x => ⟨x.val,le x.prop.1,x.prop.2⟩,continuous_subtype_val.subtype_mk _⟩
  refine ⟨pullH ℂ j 2 ξ,fun t m => ?_⟩
  rw [← pullH_comp_apply]; rfl

omit [LocalKit] in
lemma flat_of (hU : U ∈ 𝓝 s) (ξ)
    (h : ∀ᶠ t in 𝓝 s, ∀ m, x t = pullH ℂ (n.inclusion U t m) 2 ξ) :
    n.Flat s x := by
  obtain ⟨η,e⟩ := restrict (Set.inter_subset_left (t := _)) ξ
  exact ⟨_,inter_mem hU h,η,fun t m => (m.2 m.1).trans (e t m).symm⟩

lemma unique (hs : n.Good s) (hx : n.Flat s x) (hy : n.Flat s y) (e : x s = y s) :
    ∀ᶠ t in 𝓝 s, x t = y t := by
  obtain ⟨U,hU,ξ,ex⟩ := hx
  obtain ⟨V,hV,η,ey⟩ := hy
  obtain ⟨B,nB,l,r⟩ := neighborhoods hs _ (inter_mem hU hV)
  obtain ⟨a,ea⟩ := restrict (l.trans Set.inter_subset_left) ξ
  obtain ⟨b,eb⟩ := restrict (l.trans Set.inter_subset_right) η
  have : a = b := (r s (mem_of_mem_nhds nB)).injective (by rw [ea,eb,← ex,← ey,e])
  filter_upwards [nB] with t m
  rw [ex _ (l m).1,ey _ (l m).2,← ea t m,← eb t m,this]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Patch
variable (p : Patch n (n.eqn s) ι)

def near (t) := p.W.U ∈ 𝓝 (n.eqn t)
lemma nbNear (m : p.near t) : ∀ᶠ u in 𝓝 t, p.near u :=
  n.eqn.continuous.continuousAt (eventually_eventually_nhds.mpr m)

def mark (t) (m : p.near t) : (ι → ℂ) ≃ₗ[ℂ] n.H t :=
  (p.atForm (n.eqn t) m).toC

open Classical in
def sec (v : ι → ℂ) : n.Sec :=
  fun u => if h : p.near u then p.mark u h v else 0

lemma flat_of_mark (m : p.near t) (v : ι → ℂ)
    (h : ∀ᶠ u in 𝓝 t, ∀ e, x u = p.mark u e v) : n.Flat t x := by
  obtain ⟨ξ,eq⟩ := (bij p.W p.self ℂ 2).surjective (p.toC v)
  refine flat_of (U := Window.V _) (n.eqn.continuous.continuousAt m) ξ ?_
  filter_upwards [h,p.nbNear m] with u k l z
  rw [k l,← parallel _ p.self,eq]
  exact (p.between_toC l v).symm

lemma sec_eq (v) (m : p.near t) : p.sec v t = p.mark t m v := dite_eq_left m

lemma flat_sec (m : p.near t) (v) : n.Flat t (p.sec v) :=
  p.flat_of_mark m v (Eventually.of_forall fun _ => p.sec_eq v)

lemma marked (m : p.near t) (hx : n.Flat t x) (v) (h : x t = p.mark t m v) :
    ∀ᶠ u in 𝓝 t, ∀ e, x u = p.mark u e v := by
  filter_upwards [unique (p.atForm _ m).good hx (p.flat_sec m v)
    (h.trans (p.sec_eq _ m).symm)] with u k e
  rw [k,p.sec_eq v e]

lemma basis (b : Basis ι ℂ (ι → ℂ)) (m : p.near t) :
    (∀ y, n.Flat t y ↔ ∃ c : ι → ℂ, ∀ᶠ u in 𝓝 t, y u = ∑ i, c i • p.sec (b i) u) ∧
    ∃ b' : Basis ι ℂ (n.H t), ∀ i, b' i = p.sec (b i) t := by
  refine ⟨fun y => ?_,b.map (p.mark t m),fun i => ?_⟩
  · constructor
    · intro hx
      obtain ⟨v,h⟩ := (p.mark t m).surjective (y t)
      refine ⟨b.repr v,?_⟩
      filter_upwards [p.marked m hx v h.symm,p.nbNear m] with u k e
      simp_rw [k e,p.sec_eq _ e,← map_smul,← map_sum,b.sum_repr]
    · rintro ⟨c,h⟩
      refine p.flat_of_mark m (∑ i, c i • b i) ?_
      filter_upwards [h] with u k e
      simp_rw [k,p.sec_eq _ e,map_sum,map_smul]
  · rw [Basis.map_apply,p.sec_eq _ m]

lemma prim_fwd [Geometry] (m : p.near t) (v)
    (h : p.toC v ∈ n.primC s) : p.mark t m v ∈ n.primC t := by
  let M := p.W.between p.self (p.atForm _ m).self
  have le : n.primC s ≤ (n.primC t).comap ((M.map ℂ 2).toLinearMap) := by
    let g := between n.inter _ p.self (p.atForm _ m).self
    apply Submodule.span_le.mpr
    rintro _ ⟨w,⟨i,r⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨g.e w,⟨(g.integral _).mpr i,?_⟩,(M.extend w).symm⟩
    change n.inter.B t (n.inter.h t) (g.e w) = 0
    rw [← g.map_h,g.pairing]
    exact r
  rw [show p.mark t m v = _ from (p.between_toC m v).symm]
  exact le h

lemma prim_iff [Geometry] (m : p.near t) (v) :
    p.toC v ∈ n.primC s ↔ p.mark t m v ∈ n.primC t :=
  ⟨p.prim_fwd m _, (p.atForm _ m).prim_fwd p.nb _⟩

/-- Equation matrix in a marking represents L. -/
structure Models (L : n.Row) (A : Form n → (ι → ℂ) →L[ℂ] n.Target) : Prop
    extends p.Equations A where
  surj : ∀ᶠ t in 𝓝 s, Surjective (A (n.eqn t))
  mat : ∀ᶠ t in 𝓝 s, ∀ m v, L t (p.mark t m v) = A (n.eqn t) v

omit [LocalKit] in
lemma clm_diff (f : n.Space → (ι → ℂ) →L[ℂ] n.Target)
    (h : ∀ v, DifferentiableAt ℂ (fun t => f t v) s) :
    DifferentiableAt ℂ f s := by
  let j : ((ι → ℂ) →L[ℂ] n.Target) →ₗ[ℂ] (ι → n.Target) :=
    LinearMap.pi fun i => (ContinuousLinearMap.apply ℂ _ (Pi.single i 1)).toLinearMap
  have i : Injective j := by
    intro A B e
    ext v : 1
    rw [← (Pi.basisFun ℂ ι).sum_repr v,map_sum,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,map_smul,Pi.basisFun_apply]
    exact congrArg _ (congrFun e k)
  obtain ⟨a,r⟩ := factor j LinearMap.id (by rw [LinearMap.ker_eq_bot.mpr i]; exact bot_le)
  have d : DifferentiableAt ℂ (j ∘ f) s := differentiableAt_pi.mpr fun _ => h _
  have eq : f = a.toContinuousLinearMap ∘ (j ∘ f) := funext fun _ => (r _).symm
  rw [eq]
  exact a.toContinuousLinearMap.differentiableAt.comp _ d

lemma models {L} (h : n.QuotientFrame s L) : ∃ A, p.Models L A := by
  classical
  let f (t) : (ι → ℂ) →L[ℂ] n.Target :=
    if m : p.near t then ((L t).comp (p.mark t m).toLinearMap).toContinuousLinearMap else 0
  let A := f ∘ n.eqn.symm
  have e t : A (n.eqn t) = f t := congrArg f (n.eqn.symm_apply_apply t)
  refine ⟨A,⟨?_,?_⟩,?_,?_⟩
  · have d : AnalyticAt ℂ f s := by
      apply Analytic.analyticAt_iff.mpr
      filter_upwards [p.nbNear p.nb,h] with t m k
      refine clm_diff f fun v => (k.2.2.2 _ (p.flat_sec m v)).congr_of_eventuallyEq ?_
      filter_upwards [p.nbNear m] with u b
      rw [p.sec_eq _ b]; simp [f,b]
    exact .comp (by simpa) (n.eqn.symm.analyticAt _)
  · rw [← n.eqn.map_nhds_eq s,eventually_map]
    filter_upwards [p.nbNear p.nb,h] with t m k v
    rw [p.atForm_flag _ m,e, show f t = _ from dite_eq_left m,
      ← (p.atForm _ m).fil,← k.2.1]
    rfl
  · filter_upwards [p.nbNear p.nb,h] with t m k
    rw [e, show f t = _ from dite_eq_left m]
    exact k.2.2.1.comp (p.mark t m).surjective
  · refine Eventually.of_forall fun t m v => ?_
    rw [e, show f t = _ from dite_eq_left m]; rfl

variable {p} {L} {A : Form n → (ι → ℂ) →L[ℂ] n.Target}

lemma Models.frame (h : p.Models L A) : n.QuotientFrame s L := by
  have d : AnalyticAt ℂ (A ∘ n.eqn) s := h.holo.comp (n.eqn.analyticAt s)
  filter_upwards [p.nbNear p.nb,d.eventually_analyticAt,
    n.eqn.continuous.continuousAt.eventually h.ker,h.surj,
    eventually_eventually_nhds.mpr h.mat] with t m dt k j g
  let q := p.atForm _ m
  refine ⟨q.good,?_,?_,fun y hy => ?_⟩
  · ext x
    obtain ⟨v,rfl⟩ := (p.mark t m).surjective x
    rw [LinearMap.mem_ker,g.self_of_nhds,k,p.atForm_flag _ m]
    exact (q.fil v).symm
  · intro z
    obtain ⟨v,rfl⟩ := j z
    exact ⟨_,g.self_of_nhds m v⟩
  · obtain ⟨v,e⟩ := (p.mark t m).surjective (y t)
    let b := ContinuousLinearMap.apply ℂ n.Target v
    refine (b.differentiableAt.comp _ dt.differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [p.marked m hy _ e.symm,g,p.nbNear m] with u i gu r
    rw [i r,gu]; rfl

lemma models_of_eq (h : p.Equations A) : ∃ L, p.Models L A := by
  classical
  refine ⟨fun t => if m : p.near t then (A (n.eqn t)).toLinearMap.comp
    (p.mark t m).symm.toLinearMap else 0, h, ?_, ?_⟩
  · filter_upwards [p.nbNear p.nb,n.eqn.continuous.continuousAt.eventually h.ker]
      with t m k
    rw [p.atForm_flag _ m] at k
    let j := (A (n.eqn t)).toLinearMap
    have z : LinearMap.ker j = (p.atForm _ m).F1 := SetLike.ext k
    suffices LinearMap.range j = ⊤ from LinearMap.range_eq_top.mp this
    apply Submodule.eq_top_of_finrank_eq
    rw [← j.quotKerEquivRange.finrank_eq,z,(p.atForm _ m).dim_quot,target_dim]
  · refine Eventually.of_forall fun t m v => ?_
    simp [m]

end Patch

public lemma extend_frame (hs : n.Good s) (L₀ : n.H s →ₗ[ℂ] (Fin n.p → ℂ))
    (k : LinearMap.ker L₀ = filOne (n.X s)) : ∃ L, n.QuotientFrame s L ∧ L s = L₀ := by
  obtain ⟨_,⟨p⟩⟩ := patch hs
  obtain ⟨A,h,e⟩ := p.equations (L₀.comp p.toC.toLinearMap).toContinuousLinearMap
    (fun v => by rw [← p.fil,← k]; rfl)
  obtain ⟨L,g⟩ := Patch.models_of_eq h
  refine ⟨L,g.frame,LinearMap.ext fun x => ?_⟩
  obtain ⟨v,rfl⟩ := (p.mark s p.nb).surjective x
  erw [g.mat.self_of_nhds,e]; rfl

lemma frame (hs : n.Good s) : ∃ L, n.QuotientFrame s L := by
  obtain ⟨_,⟨p⟩⟩ := patch hs
  have : Module.Finite ℂ (n.H s) := Module.Finite.equiv p.toC
  let F := filOne (n.X s)
  obtain ⟨e⟩ : Nonempty ((_ ⧸ F) ≃ₗ[ℂ] n.Target) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (p.fil_dim.trans target_dim.symm)
  obtain ⟨L,h,-⟩ := extend_frame hs (e.toLinearMap.comp F.mkQ) (by simp [F])
  exact ⟨L,h⟩

namespace Patch
variable (p : Patch n (n.eqn s) ι)
open Equations

lemma transv {I : Type} (w : I → H2 (n.X s)) (j : ∀ i, n.Primitive11 s (w i))
    (h : ∀ A : Form n → (ι → ℂ) →L[ℂ] n.Target, p.Equations A →
      Surjective (fun v i => obstruction A (n.eqn s) (p.coord (w i)) v)) :
    n.IsTransverse s w := by
  refine ⟨j,fun L hl x hx y => ?_⟩
  obtain ⟨A,g⟩ := p.models hl
  obtain ⟨u,e⟩ := h A g.toEquations y
  obtain ⟨v,rfl⟩ := n.eqn.surjective u
  refine ⟨v,funext fun i => ?_⟩
  let b := ContinuousLinearMap.apply ℂ n.Target (p.coord (w i))
  have d := b.hasFDerivAt.comp s
    (g.holo.differentiableAt.hasFDerivAt.comp s n.eqn.hasFDerivAt)
  have eq : (fun t => L t (x i t)) =ᶠ[𝓝 s] b ∘ A ∘ n.eqn := by
    have m := p.marked p.nb (hx i).1 (p.coord (w i))
      ((hx i).2.trans (p.toC_coord _).symm)
    filter_upwards [p.nbNear p.nb,m,g.mat] with t k r z
    rw [r k,z]; rfl
  beta_reduce
  rw [(d.congr_of_eventuallyEq eq).fderiv]
  exact congrFun e i

open Groups
def test : p.H11 →ₗ[ℂ] Form n →ₗ[ℂ] canDual n where
  toFun x := (pair n (p.lam x)).comp (equation n).toLinearMap
  map_add' _ _ := by simp; rfl
  map_smul' _ _ := by simp; rfl

-- Same trick as Real.transversal_real.
lemma real_test (h : Rich n (n.eqn s)) :
    ∃ x : p.H11, star x.val = x.val ∧ Surjective (p.test x) := by
  obtain ⟨x,r,-⟩ := p.rich_lift h
  let y : p.H11 := ⟨star x.val, by
    change x.val ∈ conjSub p.H11
    rw [p.conj_piece]
    exact x.prop⟩
  let v (z : ℂ) := z • x + (1-z) • y
  have rv : VRegular v := (vRegular_const.smul regular_id).add
    (vRegular_const.smul (regular_const.sub regular_id))
  have i : Surjective (p.test (v 1)) := by
    rw [show v 1 = x by simp [v]]
    exact r.surj.comp (equation n).surjective
  obtain ⟨D,rD,ne,good⟩ := test_injective ((rv.map p.test).map Dual.transpose) 1
    (LinearMap.dualMap_injective_iff.mpr i)

  let z (t : ℝ) : ℂ := ⟨1/2,t⟩
  have hz : Injective z := fun _ _ e => congrArg Complex.im e
  have mem : 1 ∈ zClosure (Set.range z) := by
    rw [zClosure_eq_univ_of_infinite (Set.infinite_range_of_injective hz)]
    trivial
  obtain ⟨t,ht⟩ : ∃ t, D (z t) ≠ 0 := by
    by_contra! eq
    apply ne
    refine rD.eqOn_zClosure regular_const ?_ mem
    rintro _ ⟨t,rfl⟩; exact eq t

  have bar : star (z t) = 1-z t := by apply Complex.ext <;> norm_num [z]
  refine ⟨v (z t),?_, LinearMap.dualMap_injective_iff.mp (good _ ht)⟩
  change star (z t • x.val + (1-z t) • star x.val) = z t • x.val + (1-z t) • star x.val
  rw [star_add,star_smul,star_smul,star_star,star_sub,star_one,bar,sub_sub_cancel,add_comm]

variable [Geometry]

include p
lemma one (r : Rich n (n.eqn s)) : ∃ w, w ≠ 0 ∧ n.IsTransverse s (fun _ : Unit => w) := by
  obtain ⟨x,h,l⟩ := p.real_test r
  obtain ⟨y,e⟩ := p.coord_onto h
  let P := n.inter
  let c := P.B s (P.h s) y / n.d
  let w := y - c • P.h s
  have sur (A : Form n → (ι → ℂ) →L[ℂ] n.Target) (k : p.Equations A) :
      Surjective (obstruction A (n.eqn s) (p.coord w)) := by
    unfold w
    rw [map_sub,map_smul,map_sub,← Complex.coe_smul,map_smul,Prim.hyper_zero P k,
      smul_zero,sub_zero,e]
    obtain ⟨a,t⟩ := k.factor_at x
    have eq v : a (obstruction A (n.eqn s) x.val v) = p.test x v := t v
    have j : Surjective a := by
      rintro z; obtain ⟨v,rfl⟩ := l z; exact ⟨_,eq v⟩
    have i : Injective a := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [target_dim,Subspace.dual_finrank_eq,finrank_can])).mpr j
    intro z; obtain ⟨v,g⟩ := l (a z); exact ⟨_,i ((eq v).trans g)⟩
  refine ⟨w,?_,p.transv _ (fun _ => ?_) ?_⟩
  · intro z
    obtain ⟨_,f⟩ := frame p.good
    obtain ⟨A,k⟩ := p.models f
    obtain ⟨v,i⟩ := sur A k.toEquations (fun _ => 1)
    rw [z,map_zero,map_zero] at i
    have pos : 0 < n.p := Nat.choose_pos (by have := n.ge; omega)
    exact zero_ne_one (congrFun i ⟨0,pos⟩)
  · refine ⟨?_,(hdg _).sub_mem ?_ ((hdg _).smul_mem _ (P.h_hdg s p.good))⟩
    · change P.B s (P.h s) (y - (_ / _) • _) = 0
      rw [map_sub,map_smul,P.square s p.good,smul_eq_mul,div_mul_cancel₀ _ (d_ne n),sub_self]
    · rw [p.coord_hdg,e]; exact x.prop
  · intro A k z
    obtain ⟨v,i⟩ := sur A k (z ())
    exact ⟨v,funext fun _ => i⟩

lemma quartic (hd : n.d = 4) (k : ℕ) (w : Fin k → H2 (n.X s))
    (hi : LinearIndependent ℝ w) (j : ∀ i, n.Primitive11 s (w i)) :
    n.IsTransverse s w := by
  let P := n.inter
  let v (i : Option (Fin k)) := p.coord (i.casesOn' (P.h s) w)
  refine p.transv _ j (fun A h => h.transversal_four hd v ?_ ?_ (Prim.hyper_zero P h))
  · have le : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker (P.B s (P.h s)) :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (j i).1)
    exact p.coord_indep (hi.option (fun m => d_ne n ((P.square s p.good).symm.trans (le m))))
  · intro i; unfold v; rw [← p.coord_hdg]; cases i with
    | none => exact P.h_hdg s p.good
    | some i => exact (j i).2

end Patch

variable [Geometry]

public theorem facts (v : Variation) (hs : n.Good s) : n.LocalFacts s ∧
    (Rich n (n.eqn s) → ∃ w, w ≠ 0 ∧ n.IsTransverse s (fun _ : Unit => w)) := by
  obtain ⟨k,⟨p⟩⟩ := patch hs
  refine ⟨⟨?_,isBaseChange_extendH_pt ..,?_,neighborhoods hs,?_,fun _ _ => unique hs,
    ?_,?_,frame hs,p.quartic⟩,p.one⟩
  · have g := Geometry.basic hs
    obtain ⟨b⟩ := lattice.basis _ _ inf_le_left (g.primitive_rank v)
    refine ⟨b,lattice.basis_indep inf_le_left b,?_,(lattice.basis_span b).trans g.primitive_span⟩
    erw [← Submodule.span_span_of_tower ℤ, lattice.basis_span_Z b]
    rfl
  · intro U m
    exact .of_comp (n.inclusion U s m).continuous continuous_subtype_val.snd
      ((n.eqn s).ι.isEmbedding_an _)
  · intro ξ
    obtain ⟨a,rfl⟩ := p.toC.surjective ξ
    exact ⟨_,p.flat_sec p.nb a,p.sec_eq a p.nb⟩
  · exact ⟨k,_,(p.nbNear p.nb).mono fun _ m => p.basis (Pi.basisFun ℂ _) m⟩
  · intro x hx i
    obtain ⟨a,e⟩ := p.toC.surjective (x s)
    filter_upwards [p.marked p.nb hx _ e.symm,p.nbNear p.nb] with t k m
    rw [k m,← p.prim_iff,e]
    exact i

/-! Optional explicit coordinates. -/

public theorem moving_matrix (hs : n.Good s) :
    ∃ k : ℕ, ∃ T : ∀ t, (Fin k → ℂ) →ₗ[ℂ] n.H t,
      (∀ᶠ t in 𝓝 s, Injective (T t) ∧ LinearMap.range (T t) = n.primC t ∧
        ∀ v, n.Flat t (fun u => T u v)) ∧
      ∀ L, n.QuotientFrame s L →
        let A := fun t => ((L t).comp (T t)).toContinuousLinearMap
        AnalyticAt ℂ A s ∧
        ∀ (I : Type) (w : I → H2 (n.X s)), n.IsTransverse s w →
          ∃ c : I → Fin k → ℂ, (∀ i, T s (c i) = n.complexify s (w i)) ∧
          Surjective (fun v i => fderiv ℂ A s v (c i)) := by
  classical
  obtain ⟨_,⟨p⟩⟩ := patch hs
  let P := (n.primC s).comap p.toC.toLinearMap
  let e := (Module.finBasis ℂ P).equivFun.symm
  let T (t) := if m : p.near t then (p.mark t m).toLinearMap.comp
    (P.subtype.comp e.toLinearMap) else 0
  have here : ∀ᶠ t in 𝓝 s, Injective (T t) ∧ LinearMap.range (T t) = n.primC t ∧
      ∀ v, n.Flat t (fun u => T u v) := by
    filter_upwards [p.nbNear p.nb] with t m
    rw [show T t = _ from dite_eq_left m]
    refine ⟨(p.mark t m).injective.comp (Subtype.val_injective.comp e.injective),?_,?_⟩
    · apply le_antisymm
      · rintro _ ⟨v,rfl⟩; exact p.prim_fwd m _ (e v).prop
      · intro x hx
        obtain ⟨v,rfl⟩ := (p.mark t m).surjective x
        obtain ⟨a,g⟩ := e.surjective ⟨v,(p.prim_iff m _).mpr hx⟩
        exact ⟨a,congrArg (p.mark t m) (congrArg Subtype.val g)⟩
    · intro v
      refine p.flat_of_mark m (e v) (Eventually.of_forall fun u h => ?_)
      rw [show T u = _ from dite_eq_left h]; rfl
  refine ⟨_,T,here,?_⟩
  intro L h A
  have d : AnalyticAt ℂ A s := by
    apply Analytic.analyticAt_iff.mpr
    filter_upwards [here,h] with t m g
    exact Patch.clm_diff _ fun v => g.2.2.2 _ (m.2.2 v)
  refine ⟨d,fun I w tr => ?_⟩
  have le : LinearMap.ker (n.wt s) ≤
      ((n.primC s).restrictScalars ℝ).comap (n.complexify s) := by
    rw [← (Geometry.basic hs).primitive_span]
    exact Submodule.span_le.mpr fun _ m => Submodule.subset_span ⟨_,m,rfl⟩
  choose c eq using fun i =>
    (here.self_of_nhds.2.1.ge (le (tr.1 i).1))
  refine ⟨c,eq,fun y => ?_⟩
  obtain ⟨v,g⟩ := tr.2 L h _ (fun i => ⟨here.self_of_nhds.2.2 (c i),eq i⟩) y
  refine ⟨v,funext fun i => Eq.trans ?_ (congrFun g i)⟩
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℂ n.Target (c i)).hasFDerivAt.comp s
    d.differentiableAt.hasFDerivAt).fderiv.symm) v

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal
