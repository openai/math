module

public import OAI.Yamabe.Continuation.ConstrainedMaps
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Thickening

namespace OAI

/-!
# Punctured gauges, topological argument

An elementary approximation argument identifying the homotopy type
of a based gauge group when the bundle on the complement of the base
point is trivial.
-/

section

/-!
An elementary criterion for a finer model of a space of maps to give its
correct homotopy type. We will use it to interpolate gauges in two
different topologies at once.
-/

open ContinuousMap Set Topology unitInterval

namespace Yamabe.Continuation.RationalCohomology.Puncture

variable {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B]
variable [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Approximate the identity of `B` by mapping continuously into the
convex cells `cell b`, then retract into the model `A`. By `small`, this
gives a right homotopy inverse to `i`. It is also a left homotopy inverse:
both maps at `a` lift into the same convex cell at `i a`.
-/
private theorem by_blending [NormalSpace B] [ParacompactSpace B]
    (i : C(A, B)) (enc : C(A, E))
    (cell : B → Set E) (cvx : ∀ b, Convex ℝ (cell b))
    (hit : ∀ b : B, ∃ z, ∀ᶠ b' in 𝓝 b, z ∈ cell b')
    (self_hit : ∀ a, enc a ∈ cell (i a))
    (decode : C({z // ∃ b, z ∈ cell b}, A))
    (retract : ∀ a, decode ⟨enc a, _, self_hit a⟩ = a)
    (small : ∀ g : C(B, {z // ∃ b, z ∈ cell b}), (∀ b, (g b).val ∈ cell b) →
      (i.comp (decode.comp g)).Homotopic (.id B)) :
    ∃ e : A ≃ₕ B, ∀ a, e a = i a := by
  obtain ⟨g₀, hg₀⟩ := exists_continuous_forall_mem_convex_of_local_const cvx hit
  let g : C(B, {z // ∃ b, z ∈ cell b}) := ⟨fun b => ⟨g₀ b, _, hg₀ b⟩, by fun_prop⟩
  refine ⟨⟨i, decode.comp g, ?_, small g hg₀⟩, fun _ => rfl⟩
  let H : I × A → E := fun p => (1 - (p.1 : ℝ)) • g₀ (i p.2) + (p.1 : ℝ) • enc p.2
  have hH (p) : H p ∈ cell (i p.2) :=
    cvx _ (hg₀ _) (self_hit _) (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
  refine ⟨⟨⟨fun p => decode ⟨H p, _, hH p⟩, by unfold H; fun_prop⟩, ?_, ?_⟩⟩
  · intro a
    change decode _ = decode (g (i a))
    congr 1; ext
    simp [H, g]
  · intro a
    refine Eq.trans ?_ (retract a)
    change decode _ = _
    congr 1; ext
    simp [H]

end Yamabe.Continuation.RationalCohomology.Puncture

end

section

open Set Function Topology

namespace Yamabe.Continuation.RationalCohomology.Puncture

variable {X : Type} [TopologicalSpace X]

/-- Data expressing values of gauges and matrix fields in one
trivialization over the punctured space, and a second trivialization at
the single base point `b`. Do **not** demand continuity everywhere! It
suffices to have continuity at pairs (field, point) when either the point
is not `b`, or the field is based.
-/
public structure EvaluationModel (b : X)
    (G S : Type) [TopologicalSpace G] [Group G] [TopologicalSpace S] [Group S]
    (A D : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] where
  ev : X → S →ₜ* G
  ext : ∀ {s t}, (∀ x, ev x s = ev x t) → s = t
  val : X → D →ₗ[ℝ] A
  ρ : C(G, A)
  encode : C(S, D)
  encode_spec : ∀ s x, val x (encode s) = ρ (ev x s)
  cont : ∀ d x, (x = b → val b d = ρ 1) →
    ContinuousAt (fun p : D × X => val p.2 p.1) (d, x)
  RegularSection : D → Prop
  surj : ∀ x a, ∃ d, RegularSection d ∧ val x d = a
  /-- Partition of unity property. -/
  approximate_in_convex_sets : ∀ s : X → Set A, (∀ x, Convex ℝ (s x)) →
    (∀ x, ∃ d, RegularSection d ∧ ∀ᶠ y in 𝓝 x, val y d ∈ s y) → ∃ d, ∀ x, val x d ∈ s x
  -- Compatible pointwise projection in both topologies:
  tube : Set A
  r : A → G
  open_tube : IsOpen tube
  mem_tube : ∀ g, ρ g ∈ tube
  cont_r : ContinuousOn r tube
  retract : ∀ g, r (ρ g) = g
  lift : D → S
  lift_cont : ContinuousOn lift {d | ∀ x, val x d ∈ tube}
  lift_spec : ∀ d, (∀ x, val x d ∈ tube) → ∀ x, ev x (lift d) = r (val x d)
variable {G S : Type} [TopologicalSpace G] [Group G] [TopologicalSpace S] [Group S]

private theorem split_translate [IsTopologicalGroup G] [PreconnectedSpace G]
    [IsTopologicalGroup S] (p : S →ₜ* G) {V : Set G} (hV : IsOpen V) (h1 : 1 ∈ V)
    (σ : C(V, S)) (hσ : ∀ v : V, p (σ v) = v.val) (g : G) :
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ ∃ s : C(U, S), ∀ u : U, p (s u) = u.val := by
  let H := p.toMonoidHom.range
  have hH : IsClopen (H : Set G) := by
    have h : IsOpen (H : Set G) :=
      H.isOpen_of_mem_nhds <| Filter.mem_of_superset (hV.mem_nhds h1)
        (fun x hx => ⟨_, hσ ⟨x, hx⟩⟩)
    exact ⟨H.isClosed_of_isOpen h, h⟩
  have hg : g ∈ (H : Set G) := by
    rw [hH.eq_univ ⟨1, H.one_mem⟩]
    exact mem_univ g
  obtain ⟨t, ht : p _ = _⟩ := hg
  refine ⟨(g⁻¹ * ·) ⁻¹' V, hV.preimage (by fun_prop), by simpa using h1,
    ⟨fun u => t * σ ⟨_, u.property⟩, by fun_prop⟩, ?_⟩
  intro u
  simp [ht, hσ]
variable {b : X} {A D : Type}
variable [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup D] [NormedSpace ℝ D]
variable (P : EvaluationModel b G S A D)

public theorem EvaluationModel.split [IsTopologicalGroup G] [PreconnectedSpace G]
    [IsTopologicalGroup S]
    [CompactSpace X] [FiniteDimensional ℝ A] (g : G) :
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ ∃ s : C(U, S), ∀ u : U, P.ev b (s u) = u.val := by
  -- Lift matrices near the identity, then project.
  have sur : Surjective (P.val b) := by
    intro a
    obtain ⟨d, _, hd⟩ := P.surj b a
    exact ⟨d, hd⟩
  obtain ⟨L, h⟩ := (P.val b).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  have hL (a) : P.val b (L a) = a := DFunLike.congr_fun h a
  let f (v : G) := P.encode 1 + L (P.ρ v - P.ρ 1)
  have cf : Continuous f :=
    continuous_const.add (L.continuous_of_finiteDimensional.comp (P.ρ.continuous.sub continuous_const))
  have base (v) : P.val b (f v) = P.ρ v := by
    dsimp [f]
    rw [map_add, hL, P.encode_spec, map_one]
    abel
  have one (x) : P.val x (f 1) = P.ρ 1 := by simp [f, P.encode_spec]
  have heu : ∀ᶠ v in 𝓝 (1 : G), ∀ x ∈ (univ : Set X), P.val x (f v) ∈ P.tube := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have c : ContinuousAt (fun z : G × X => P.val z.2 (f z.1)) (1, x) :=
      (P.cont (f 1) x (fun _ => one b)).comp₂_of_eq
        (x := (1, x)) (cf.comp continuous_fst).continuousAt continuousAt_snd rfl
    apply c.eventually
    exact P.open_tube.mem_nhds (show P.val x (f 1) ∈ _ from one x ▸ P.mem_tube 1)
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.mp heu
  have in_tube (v : V) (x) : P.val x (f v.val) ∈ P.tube := hV v.2 x trivial
  refine split_translate _ oV mV ⟨fun v => P.lift (f v.val),
    P.lift_cont.comp_continuous (cf.comp continuous_subtype_val) in_tube⟩ ?_ _
  intro v
  exact (P.lift_spec _ (in_tube v) b).trans (by rw [base, P.retract])

end Yamabe.Continuation.RationalCohomology.Puncture

end

/-!
Puncture-framing identifies the based gauge group, up to homotopy,
by an actual continuous group homomorphism.
-/

open ContinuousMap TopologicalSpace Topology Set unitInterval

noncomputable section

namespace Yamabe.Continuation.RationalCohomology.Puncture.EvaluationModel

variable {X : Type} [TopologicalSpace X]
variable {G S : Type} [TopologicalSpace G] [Group G] [TopologicalSpace S] [Group S]

variable {b : X} {A D : Type}
variable [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup D] [NormedSpace ℝ D]
variable (P : EvaluationModel b G S A D)

private theorem ker_center (s : (P.ev b).ker) : P.val b (P.encode s.val) = P.ρ 1 :=
  (P.encode_spec _ _).trans (congrArg P.ρ s.property)

/-- Matrices depending continuously on a parameter, all based. -/
private theorem val_param {Z : Type} [TopologicalSpace Z]
    {d : Z → D} {x : Z → X} (hd : Continuous d) (hx : Continuous x)
    (h : ∀ z, P.val b (d z) = P.ρ 1) :
    Continuous (fun z => P.val (x z) (d z)) :=
  continuous_iff_continuousAt.mpr fun z =>
    (P.cont (d z) (x z) (fun _ => h z)).comp₂_of_eq hd.continuousAt hx.continuousAt rfl

private theorem ker_cont : Continuous (fun z : (P.ev b).ker × X => P.ev z.2 z.1.val) := by
  have hρ : Continuous (fun z : (P.ev b).ker × X => P.ρ (P.ev z.2 z.1.val)) := by
    simp_rw [← P.encode_spec]
    exact P.val_param (by fun_prop) continuous_snd (fun z => P.ker_center z.1)
  exact (P.cont_r.comp_continuous hρ (fun _ => P.mem_tube _)).congr (fun _ => P.retract _)

private def toBasedMap [IsTopologicalGroup G] : (P.ev b).ker →ₜ* BasedMap b G where
  toFun s :=
    { val := ⟨fun x => P.ev x s.val, P.ker_cont.comp ((continuous_const (y := s)).prodMk continuous_id)⟩
      eq_one_on := by rintro _ rfl; exact s.property }
  map_one' := RelativeMap.ext fun x => map_one (P.ev x)
  map_mul' s t := RelativeMap.ext fun x => map_mul (P.ev x) s.val t.val
  continuous_toFun := RelativeMap.continuous_of_uncurry P.ker_cont

/-- A matrix field is centered and lies pointwise in a small ball around
the target. -/
private def window (r : ℝ) (f : BasedMap b G) (x : X) : Set A :=
  Metric.ball (P.ρ (f x)) r ∩ {a | x = b → a = P.ρ 1}

private def cell (r : ℝ) (f : BasedMap b G) : Set D :=
  {d | ∀ x, P.val x d ∈ P.window r f x}

private theorem window_convex (r) (f) (x) : Convex ℝ (P.window r f x) := by
  refine (convex_ball _ _).inter ?_
  intro _ ha _ hb u v _ _ huv h
  rw [ha h, hb h, ← add_smul, huv, one_smul]

private theorem cell_convex (r) (f) : Convex ℝ (P.cell r f) := by
  intro _ ha _ hb u v hu hv huv x
  rw [map_add, map_smul, map_smul]
  exact P.window_convex _ _ _ (ha x) (hb x) hu hv huv

variable {r : ℝ}

private theorem target (hr : 0 < r) (f : BasedMap b G) (x : X) : P.ρ (f x) ∈ P.window r f x :=
  ⟨Metric.mem_ball_self hr, by rintro rfl; rw [BasedMap.apply_basept]⟩

section Hit

variable [CompactSpace X] [T2Space X]

private theorem stable (f : BasedMap b G) (d : D) (x : X)
    (h : P.val x d ∈ P.window r f x) :
    ∀ᶠ z : BasedMap b G × X in 𝓝 (f, x), P.val z.2 d ∈ P.window r z.1 z.2 := by
  have ctr (hx : x = b) : P.val b d = P.ρ 1 := by simpa only [hx] using h.2 hx
  have c : ContinuousAt
      (fun z : BasedMap b G × X => dist (P.val z.2 d) (P.ρ (z.1 z.2))) (f, x) :=
    ((P.cont d x ctr).comp₂_of_eq (x := (f, x))
      (continuousAt_const (y := d)) continuousAt_snd rfl).dist
      (P.ρ.continuous.comp continuous_eval).continuousAt
  refine (c.eventually (gt_mem_nhds h.1)).and ?_
  by_cases hx : x = b
  · exact Filter.Eventually.of_forall fun z hz => by rw [hz, ctr hx]
  · have n : ∀ᶠ z : BasedMap b G × X in 𝓝 (f, x), z.2 ≠ b :=
      continuousAt_snd.eventually (eventually_ne_nhds hx)
    exact n.mono fun _ hn he => absurd he hn

private theorem exists_in_cell (hr : 0 < r) (f : BasedMap b G) :
    ∃ d, ∀ᶠ f' in 𝓝 f, d ∈ P.cell r f' := by
  have local_sol (x) : ∃ d, P.RegularSection d ∧ ∀ᶠ y in 𝓝 x, P.val y d ∈ P.window r f y := by
    obtain ⟨d, dn, hd⟩ := P.surj x (P.ρ (f x))
    have hv := P.stable f d x (hd.symm ▸ P.target hr f x)
    exact ⟨d, dn, ((continuousAt_const (x := x) (y := f)).prodMk continuousAt_id).eventually hv⟩
  obtain ⟨d, hd⟩ := P.approximate_in_convex_sets _ (P.window_convex r f) local_sol
  have hu : ∀ᶠ f' in 𝓝 f, ∀ x ∈ univ, P.val x d ∈ P.window r f' x :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ => P.stable _ _ _ (hd x)
  exact ⟨d, hu.mono fun _ h x => h x trivial⟩

end Hit

private abbrev Cells (r) := { d // ∃ f, d ∈ P.cell r f }

variable (cover : ∀ f x, P.window r f x ⊆ P.tube)

private theorem cells_center (d : P.Cells r) : P.val b d.val = P.ρ 1 := by
  obtain ⟨_, h⟩ := d.property
  exact (h b).2 rfl

include cover in
private theorem cells_tube (d : P.Cells r) (x) : P.val x d.val ∈ P.tube := by
  obtain ⟨_, h⟩ := d.property
  exact cover _ _ (h x)

private def decode : C(P.Cells r, (P.ev b).ker) where
  toFun d := ⟨P.lift d.val, show P.ev b _ = 1 from by
    rw [P.lift_spec _ (P.cells_tube cover d), P.cells_center d, P.retract]⟩
  continuous_toFun :=
    (P.lift_cont.comp_continuous continuous_subtype_val (P.cells_tube cover)).subtype_mk _

variable [IsTopologicalGroup G] [CompactSpace X] [T2Space X]

omit [T2Space X] in
private theorem small (hr : 0 < r) (g : C(BasedMap b G, P.Cells r))
    (hg : ∀ f, (g f).val ∈ P.cell r f) :
    (P.toBasedMap.toContinuousMap.comp ((P.decode cover).comp g)).Homotopic (.id _) := by
  -- Straight-line homotopy upstairs in the continuous matrix fields.
  let w (p : I × BasedMap b G) (x : X) :=
    (1 - (p.1 : ℝ)) • P.val x (g p.2).val + (p.1 : ℝ) • P.ρ (p.2 x)
  have hw (p) (x) : w p x ∈ P.window r p.2 x :=
    P.window_convex _ _ _ (hg _ x) (P.target hr _ _)
      (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
  have cw : Continuous (fun z : (I × BasedMap b G) × X => P.r (w z.1 z.2)) := by
    refine P.cont_r.comp_continuous (f := fun z : (I × BasedMap b G) × X => w z.1 z.2) ?_ (fun z => cover _ _ (hw _ _))
    have cv : Continuous (fun z : (I × BasedMap b G) × X => P.val z.2 (g z.1.2).val) :=
      P.val_param (by fun_prop) continuous_snd (fun _ => P.cells_center _)
    unfold w
    fun_prop
  let H (p : I × BasedMap b G) : BasedMap b G :=
    { val := ⟨fun x => P.r (w p x), cw.comp ((continuous_const (y := p)).prodMk continuous_id)⟩
      eq_one_on := by
        intro x hx
        change P.r (w p x) = 1
        rw [(hw p x).2 hx, P.retract] }
  refine ⟨⟨⟨H, RelativeMap.continuous_of_uncurry cw⟩, ?_, ?_⟩⟩
  · intro f
    refine RelativeMap.ext fun x => ?_
    change P.r (w (0, f) x) = P.ev x (P.lift (g f).val)
    rw [P.lift_spec _ (P.cells_tube cover (g f))]
    simp [w]
  · intro f
    refine RelativeMap.ext fun x => ?_
    change P.r (w (1, f) x) = f x
    simp [w, P.retract]

/-- The continuous group homomorphism into the based mapping space
defined by evaluation in punctured coordinates is a homotopy equivalence. -/
public theorem model [CompactSpace G] [MetrizableSpace G] :
    ∃ i : (P.ev b).ker →ₜ* BasedMap b G, ∃ e : (P.ev b).ker ≃ₕ BasedMap b G, ∀ a, e a = i a := by
  obtain ⟨r, hr, sub⟩ := (isCompact_range P.ρ.continuous).exists_thickening_subset_open
    P.open_tube (range_subset_iff.mpr P.mem_tube)
  have hcov : ∀ f x, P.window r f x ⊆ P.tube :=
    fun f x _ h => sub (Metric.ball_subset_thickening (mem_range_self (f x)) r h.1)
  let enc : C((P.ev b).ker, D) := ⟨_, P.encode.continuous.comp continuous_subtype_val⟩
  have self_hit (s) : enc s ∈ P.cell r (P.toBasedMap s) := by
    intro x
    change P.val x (P.encode s.val) ∈ _
    rw [P.encode_spec]
    exact P.target hr (P.toBasedMap s) x
  let := metrizableSpaceMetric (BasedMap b G)
  refine ⟨P.toBasedMap, by_blending P.toBasedMap.toContinuousMap enc (P.cell r) (P.cell_convex r)
    (P.exists_in_cell hr) self_hit (P.decode hcov) ?_ (P.small hcov hr)⟩
  intro s
  have htube (x) : P.val x (P.encode s.val) ∈ P.tube := hcov _ _ (self_hit s x)
  exact Subtype.ext (P.ext fun x => (P.lift_spec _ htube x).trans
    (by rw [P.encode_spec, P.retract]))

end Yamabe.Continuation.RationalCohomology.Puncture.EvaluationModel

end

end OAI
