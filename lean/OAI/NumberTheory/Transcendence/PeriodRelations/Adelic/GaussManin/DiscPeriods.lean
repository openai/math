module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.ParallelTransport
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Weight
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
import OAI.Analysis.ODE.Linear

/-!
# Periods on a disk

Any analytic solution of the Katz connection gives rise to a Betti class
over the disk (previous file). Under freeness/base change and stiffness,
we can conversely start from any such class. Its de Rham coordinates
at every point of the disk must agree locally with the local analytic solution
through the value at that point. Thus the coordinates are analytic and solve
the connection. We specialize to rational Betti bases, thus specifying
period **matrices** in frames; we can also take integral bases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open AlgebraicGeometry CategoryTheory Module Matrix Marked TopologicalSpace Function

variable {A K : Type} [CommRing A] [Field K] {i : ℤ} {n : Type}

structure Sections (X : Cell (SchFT A)) {i : ℤ} (e : n → X.HN i) : Prop where
  fiber {L : Type} [Field L] {ρ : A →+* L} (x : Fiber X ρ) (s : L →+* ℂ) :
    FormsBasis L (spec x i ∘ e)

lemma Tidy.sections [LogFam.EvalFacts] [Geo.Comparison]
    {X : Cell (SchFT A)} (h : Tidy X) (e : Basis n A (X.HN i)) :
    Sections X (i := i) e :=
  ⟨fun x s => e.formsBasis.map_bc (h.bc_spec x s _)⟩

section

variable {X : Cell (SchFT A)} {e : n → X.HN i}

abbrev ret {ρ : A →+* K} (x : Fiber X ρ) {s : K →+* ℂ} {t : A →+* ℂ}
    (hs : s.comp ρ = t) (R : Type) [Ring R] (i : ℤ) :=
  x.cart.pullBEquiv R i (Geo.hol_pt_comp hs)

lemma ret_cast {ρ : A →+* K} (x : Fiber X ρ) {s : K →+* ℂ} {t : A →+* ℂ}
    (hs : s.comp ρ = t) (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (b) :
    ret x hs S i (X.castB _ i R S b) =
      x.cell.castB _ i R S (ret x hs R i b) :=
  (x.π.postS_pullB i _ (algebraMap R S).toAddMonoidHom b).symm

variable [Geo.Comparison]

lemma ret_period {ρ : A →+* K} (x : Fiber X ρ) {s : K →+* ℂ} {t : A →+* ℂ}
    (hs : s.comp ρ = t) (v) :
    ret x hs ℂ i (X.periodN t i v) = x.cell.period s i (spec x i v) :=
  (x.π.periodN_pullN hs v).symm.trans (Cell.periodN_field ..)

lemma Sections.period (h : Sections X e) (t : A →+* ℂ) :
    FormsBasis ℂ (X.periodN t i ∘ e) := by
  let x := Fiber.std X t
  refine forms_of_bc ((IsBC.iff_bijective_id _).mpr
    (ret x (RingHom.id_comp _) ℂ i).bijective) ?_
  have f := (h.fiber x (.id _)).map_bc (Cell.isBC_period x.cell (.id _) i)
  convert! f using 1
  exact funext fun j => ret_period x (RingHom.id_comp _) _

lemma Sections.int (h : Sections X e) (t : A →+* ℂ) :
    ∃ b : Basis n ℚ (X.HB (Sp.pt t) ℚ i), X.IntegralBasis _ i b := by
  obtain ⟨_,b,hb⟩ := X.exists_integralBasis (Sp.pt t) i
  obtain ⟨d,-⟩ := h.period t
  let j := (X.castBasis _ _ ℚ ℂ b).indexEquiv d
  exact ⟨b.reindex j, hb.reindex _⟩

variable [DecidableEq n] [Fintype n]

lemma Sections.fiber_matrix (h : Sections X e)
    {ρ : A →+* K} (x : Fiber X ρ) {s : K →+* ℂ} {t : A →+* ℂ}
    (hs : s.comp ρ = t) (b : Basis n ℚ (X.HB (Sp.pt t) ℚ i)) :
    ∃ r : x.cell.Frames s i n,
      (∀ j, spec x i (e j) = r.d j) ∧
      (∀ j, ret x hs ℚ i (b j) = r.b j) ∧
      Expresses r.period.val (X.castB _ i ℚ ℂ ∘ b) (X.periodN t i ∘ e) := by
  obtain ⟨d,hd⟩ := h.fiber x s
  let r : x.cell.Frames s i n := ⟨b.map (ret x hs ℚ i), d⟩
  have ed (j) : spec x i (e j) = r.d j := congrFun hd.symm j
  have eb (j) : ret x hs ℚ i (b j) = r.b j := (b.map_apply ..).symm
  refine ⟨r,ed,eb,⟨fun j => (ret x hs ℂ i).injective ?_⟩⟩
  simp only [Function.comp_apply,map_sum,map_smul,ret_period,ret_cast,ed,eb]
  have : Cell.Frames.PeriodBC := ⟨fun _ _ _ => Cell.isBC_period ..⟩
  exact r.expresses_period.eq j

lemma Sections.point (h : Sections X e) (t : A →+* ℂ)
    (b : Basis n ℚ (X.HB (Sp.pt t) ℚ i)) :
    ∃ P : GL n ℂ, Expresses P.val (X.castB _ i ℚ ℂ ∘ b) (X.periodN t i ∘ e) := by
  obtain ⟨r,-,-,h⟩ := h.fiber_matrix (Fiber.std X t) (RingHom.id_comp _) b
  exact ⟨_,h⟩

lemma Sections.point_fiber (h : Sections X e)
    {ρ : A →+* K} (x : Fiber X ρ) {s : K →+* ℂ} {t : A →+* ℂ}
    (hs : s.comp ρ = t) (b : Basis n ℚ (X.HB (Sp.pt t) ℚ i))
    {P : GL n ℂ} (hp : Expresses P.val (X.castB _ i ℚ ℂ ∘ b) (X.periodN t i ∘ e)) :
    ∃ r : x.cell.Frames s i n,
      (∀ j, spec x i (e j) = r.d j) ∧
      (∀ j, ret x hs ℚ i (b j) = r.b j) ∧ P = r.period := by
  obtain ⟨r,hd,hb,k⟩ := h.fiber_matrix x hs b
  exact ⟨_,hd,hb,Units.ext (hp.unique k (h.period t).linearIndependent)⟩

end

section

variable {X : Cell (SchFT A)}

set_option backward.isDefEq.respectTransparency false in
lemma ret_integral {ρ : A →+* K} (x : Fiber X ρ) {s : K →+* ℂ} {t : A →+* ℂ}
    (hs : s.comp ρ = t) {b : Basis n ℚ (X.HB (Sp.pt t) ℚ i)}
    (h : X.IntegralBasis _ i b) {b' : Basis n ℚ (x.cell.HB (Sp.pt s) ℚ i)}
    (hb : ∀ j, ret x hs ℚ i (b j) = b' j) :
    x.cell.IntegralBasis _ i b' := by
  refine h.transport (ret x hs ℤ i) ((ret x hs ℚ i).toLinearMap.restrictScalars ℤ)
    (fun z => (ret_cast x hs ℤ ℚ z).symm) ?_ (fun j => (hb j).symm)
  rw [Set.range_eq_univ.mpr (ret x hs ℤ i).surjective, Submodule.span_univ]

end

open Polynomial Topology

def DiskStiff (X : Cell (SchFT A)) : Prop :=
  ∀ {U : Set ℂ} (q : C(U,(Sp A).pt ℂ)), X.Stiff (SFT.anOver _) q

structure Window (p : K[X]) (σ : K →+* ℂ) (U : Set ℂ) where
  pt : LineProbe p σ U
  probe : C(U,(Sp (Loc p)).pt ℂ)
  spec (z : U) : probe z = Sp.pt (pt.eval z)
  isOpen : IsOpen U
  convex : Convex ℝ U
  nonempty : U.Nonempty

variable {p : K[X]} {σ : K →+* ℂ} {U : Set ℂ}

namespace Window
variable (w : Window p σ U)

theorem exists_small {z : ℂ} (hz : z ∈ Domain p σ) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (Window p σ U) := by
  obtain ⟨r,hr,⟨b⟩⟩ := LineProbe.small hz
  have h := Metric.mem_ball_self (x := z) hr
  exact ⟨_,h,⟨b,b.probe,fun _ => rfl,Metric.isOpen_ball,convex_ball _ _,z,h⟩⟩

abbrev eval := w.pt.eval

abbrev total (X : Cell (SchFT (Loc p))) (i : ℤ) :=
  X.probeB w.probe ℚ i

variable {X : Cell (SchFT (Loc p))}

abbrev ev (X : Cell (SchFT (Loc p))) (i : ℤ) (z : U) :=
  X.evB ℚ i w.probe z (w.spec z)

lemma ev_bij (h : DiskStiff X) (z : U) :
    Bijective (w.ev X i z) :=
  convex_bij ℚ i (h w.probe) w.convex z _

def evIso (h : DiskStiff X) (z : U) (i : ℤ) :
    w.total X i ≃ₗ[ℚ] X.HB (Sp.pt (w.eval z)) ℚ i :=
  .ofBijective (w.ev X i z) (w.ev_bij h z)

def atPoint (h : DiskStiff X) (b : Basis n ℚ (w.total X i)) (z : U) :
    Basis n ℚ (X.HB (Sp.pt (w.eval z)) ℚ i) :=
  b.map (w.evIso h z i)

lemma atPoint_apply (h : DiskStiff X) (b : Basis n ℚ (w.total X i)) (z : U) (j) :
    w.atPoint h b z j = w.ev X i z (b j) :=
  b.map_apply _ _

set_option backward.isDefEq.respectTransparency false in
lemma int_all (h : DiskStiff X) (b : Basis n ℚ (w.total X i)) (z : U)
    (hb : X.IntegralBasis _ i (w.atPoint h b z)) (z' : U) :
    X.IntegralBasis _ i (w.atPoint h b z') := by
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (w.convex.isPathConnected w.nonempty)
  let path := PathConnectedSpace.somePath z z'
  let tr (R : Type) [Ring R] : X.HB (Sp.pt (w.eval z)) R i ≃ₗ[R] X.HB (Sp.pt (w.eval z')) R i :=
    (h w.pt.probe).tr R i (.mk path)
  refine hb.transport (tr ℤ) ((tr ℚ).toLinearMap.restrictScalars ℤ)
    (fun x => (h w.pt.probe).postS_tr ℤ i (algebraMap ℤ ℚ).toAddMonoidHom _ x) ?_ ?_
  · rw [Set.range_eq_univ.mpr (tr ℤ).surjective, Submodule.span_univ]
  · intro j
    rw [atPoint_apply, atPoint_apply]
    exact ((h w.pt.probe).tr_ev ℚ i path w.probe path.toContinuousMap (fun t => w.spec _)
      path.source path.target (e₀ := w.spec z) (e₁ := w.spec z') (b j)).symm

lemma integral_basis [Geo.Comparison] (h : DiskStiff X) {e : n → X.HN i} (he : Sections X e) :
    ∃ b : Basis n ℚ (w.total X i), ∀ z, X.IntegralBasis _ i (w.atPoint h b z) := by
  obtain ⟨z⟩ := w.nonempty.to_subtype
  obtain ⟨b,hb⟩ := he.int (w.eval z)
  let b' := b.map (w.evIso h z i).symm
  have eq : w.atPoint h b' z = b :=
    DFunLike.ext _ _ fun j => (b'.map_apply _ _).trans (by
      rw [show b' j = _ from b.map_apply _ _, LinearEquiv.apply_symm_apply])
  exact ⟨b', w.int_all h b' z (eq.symm ▸ hb)⟩

/-! ## Local equation -/

variable [Fintype n] {op : AddMonoid.End (X.HN i)} {e : n → X.HN i}

abbrev ProbeB (b : LineProbe p σ U) (X : Cell (SchFT (Loc p))) (i : ℤ) :=
  X.probeB b.probe ℂ i

abbrev restrictEval (b : LineProbe p σ U) (z : U) :
    ProbeB b X i →ₗ[ℂ] X.HB (Sp.pt (b.eval z)) ℂ i :=
  X.evB ℂ i b.probe z rfl

def subpt {V : Set ℂ} (sub : V ⊆ U) : LineProbe p σ V where
  eval z := w.eval (Set.inclusion sub z)
  spec _ := w.pt.spec _

abbrev evCast (z : U) (b : w.total X i) :=
  X.castB _ i ℚ ℂ (w.ev X i z b)

lemma res {V : Set ℂ} (sub : V ⊆ U) (b : w.total X i) :
    ∃ c : ProbeB (w.subpt sub) X i,
      ∀ z : V, restrictEval _ z c = w.evCast (Set.inclusion sub z) b := by
  let t : X.probeB w.probe ℂ i := X.postS _ i (algebraMap ℚ ℂ).toAddMonoidHom b
  refine ⟨X.resB ℂ i _ _ (.inclusion sub) (fun z => w.spec _) t, fun z => ?_⟩
  erw [restrictEval, Cell.evB_resB]
  exact (X.postS_evB ℚ i w.probe (algebraMap ℚ ℂ).toAddMonoidHom _ (w.spec _) b).symm

variable {C : n → n → Loc p}

def coords (e : n → X.HN i) (z : U) (b : w.total X i) (v : n → ℂ) : Prop :=
  w.evCast z b = ∑ l, v l • X.periodN (w.eval z) i (e l)

lemma coords_unique [Geo.Comparison] (he : Sections X e)
    {z : U} {b : w.total X i} {f g : n → ℂ}
    (hf : w.coords e z b f) (hg : w.coords e z b g) : f = g :=
  funext (Fintype.linearIndependent_iffₛ.mp (he.period (w.eval z)).linearIndependent f g
    (hf.symm.trans hg))

lemma flow_coords (hf : Flow X i op) (h : DiskStiff X)
    (he : ∀ j, op (e j) = ∑ l, C l j • e l)
    {V : Set ℂ} (sub : V ⊆ U) (cv : Convex ℝ V) (o : IsOpen V)
    (g : n → ℂ → ℂ)
    (ode : ∀ l, ∀ z : V, HasDerivAt (g l)
      (-(∑ j, w.eval (Set.inclusion sub z) (C l j) * g j z)) z)
    (b : w.total X i) (z : V)
    (init : w.coords e (Set.inclusion sub z) b (fun l => g l z)) (t : V) :
    w.coords e (Set.inclusion sub t) b (fun l => g l t) := by
  obtain ⟨c,k⟩ := hf ⟨V,o⟩ (w.subpt sub) e C he g ode
  obtain ⟨c',k'⟩ := w.res sub b
  have inj : Injective (restrictEval (X := X) (i := i) (w.subpt sub) z) :=
    (convex_bij ℂ i (h (w.subpt sub).probe) cv z rfl).injective
  obtain rfl := inj ((k z).trans (init.symm.trans (k' z).symm))
  exact (k' t).symm.trans (k t)

variable [Geo.Comparison]

lemma deriv_coords (hf : Flow X i op) (h : DiskStiff X) (hsec : Sections X e)
    (he : ∀ j, op (e j) = ∑ l, C l j • e l)
    (b : w.total X i) (f : n → ℂ → ℂ)
    (fc : ∀ z : U, w.coords e z b (fun l => f l z))
    (l) (z : U) :
    HasDerivAt (f l) (-(∑ j, w.eval z (C l j) * f j z)) z := by
  choose D hD eD using fun i j => analytic_loc σ (C i j)
  obtain ⟨r,hr,sub,k⟩ := OAI.Analysis.ODE.Linear.matrix D
    (fun i j => hD i j z (w.pt.sub z.property)) U (w.isOpen.mem_nhds z.property)
  obtain ⟨g,ig,ode⟩ := k (fun l => f l z)
  have hg (l) (t : Metric.ball z.val r) : HasDerivAt (g l)
      (-(∑ j, w.eval (Set.inclusion sub t) (C l j) * g j t)) t := by
    simp_rw [← eD _ _ _ _ (w.pt.spec (Set.inclusion sub t))]
    exact ode l _ t.property
  let z' := (⟨z.val,Metric.mem_ball_self hr⟩ : Metric.ball z.val r)
  have init : w.coords e (Set.inclusion sub z') b (fun l => g l z') := by
    rw [show _ = _ from funext ig]
    exact fc z
  simp_rw [← ig]
  refine (hg l z').congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds _ hr] with t ht
  have c := w.flow_coords hf h he sub (convex_ball ..) Metric.isOpen_ball g hg b z' init ⟨t,ht⟩
  exact congrFun (w.coords_unique hsec (fc _) c) l

variable [DecidableEq n]

def Reads (e : n → X.HN i) (b : Basis n ℚ (w.total X i)) (P : ℂ → GL n ℂ) : Prop :=
  ∀ z : U, ∀ {L : Type} [Field L] {ρ : Loc p →+* L} (x : Fiber X ρ)
    {s : L →+* ℂ} (hs : s.comp ρ = w.eval z),
    ∃ r : x.cell.Frames s i n,
      (∀ j, GaussManin.spec x i (e j) = r.d j) ∧
      (∀ j, ret x hs ℚ i (w.ev X i z (b j)) = r.b j) ∧
      P z = r.period

theorem period_matrices (hf : Flow X i op) (h : DiskStiff X) (hsec : Sections X e)
    (he : ∀ j, op (e j) = ∑ l, C l j • e l) (b : Basis n ℚ (w.total X i)) :
    ∃ P : ℂ → GL n ℂ,
      w.Reads e b P ∧
      (∀ l j, AnalyticOnNhd ℂ (fun t => (P t).val l j) U) ∧
      (∀ l j, ∀ z : U, HasDerivAt (fun t => (P t).val l j)
        (-(∑ m, w.eval z (C l m) * (P z).val m j)) z) := by
  choose P₀ h₀ using (fun z : U => hsec.point (w.eval z) (w.atPoint h b z))
  let P := Function.extend Subtype.val P₀ (fun _ => 1)
  have hp (z : U) : Expresses (P z).val (X.castB _ i ℚ ℂ ∘ w.atPoint h b z)
      (X.periodN (w.eval z) i ∘ e) :=
    (show P z = P₀ z from Subtype.val_injective.extend_apply P₀ _ z).symm ▸ h₀ z
  have der (l j) (z : U) := w.deriv_coords hf h hsec he (b j)
    (fun m t => (P t).val m j) (fun y => by
      rw [coords,evCast,←w.atPoint_apply h]
      exact (hp y).eq j) l z
  refine ⟨P, ?_, fun l j => DifferentiableOn.analyticOnNhd
    (fun z hz => (der l j ⟨z,hz⟩).differentiableAt.differentiableWithinAt) w.isOpen, der⟩
  intro z _ _ _ x s hs
  simp_rw [←w.atPoint_apply h]
  exact hsec.point_fiber x hs (w.atPoint h b z) (hp z)

end Window

theorem analytic_integral [Geo.Comparison] [Betti.AnRegular] [LogFam.EvalFacts]
    {X : Cell (SchFT (Loc p))} (h : DiskStiff X) (k : Tidy X)
    [DecidableEq n] [Fintype n] (e : Basis n (Loc p) (X.HN i))
    (w : Window p σ U) :
    ∃ P : ℂ → GL n ℂ,
      (∀ l j, AnalyticOnNhd ℂ (fun t => (P t).val l j) U) ∧
      ∀ z : U, ∀ {L : Type} [Field L] {ρ : Loc p →+* L} (x : Fiber X ρ)
        {s : L →+* ℂ}, s.comp ρ = w.eval z →
        ∃ r : x.cell.Frames s i n,
          (∀ j, spec x i (e j) = r.d j) ∧
          P z = r.period ∧ x.cell.IntegralBasis _ i r.b := by
  have he := k.sections e
  obtain ⟨b,hb⟩ := w.integral_basis h he
  obtain ⟨op,hf,-⟩ := exists_flow X k.smooth i
  obtain ⟨P,hP,a,-⟩ := w.period_matrices hf h he
    (C := fun l j => e.repr (op (e j)) l) (fun j => (e.sum_repr _).symm) b
  refine ⟨P,a,?_⟩
  intro z _ _ _ x _ hs
  obtain ⟨r,hd,eq,hp⟩ := hP z x hs
  exact ⟨r,hd,hp,ret_integral x hs (hb z) (fun j => by rw [Window.atPoint_apply,eq])⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
