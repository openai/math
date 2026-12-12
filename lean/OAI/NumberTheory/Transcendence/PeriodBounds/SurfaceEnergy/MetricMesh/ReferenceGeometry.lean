module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.BoundaryCharts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Calibration
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.StandardCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.BoundaryRegularity
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Reading pin: triangle meshes and reference geometry

For interpreting *Arithmetic estimates*. Backing facts collected for convenience.
See AtlasRelease MetricMesh.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal ContDiff

universe u

variable {ι : Type}

-- The link adjacency on corners is simply sewing.
def atCorner (a : ι × ℂ) : Prop := ∃ j, a.2 = corner j

def touches (M : Mesh ι) (a b : ι × ℂ) : Prop :=
  atCorner a ∧ atCorner b ∧ M.Stitch a b

structure MeshPins (M : Mesh ι) {S : Type} [t : TopologicalSpace S]
    (p : ι → ℂ → S) : Prop where
  quotientSet {i j z w} (hz : z ∈ patch) (hw : w ∈ patch) :
    p i z = p j w ↔ M.Rel (i,z) (j,w)
  interiors {i j z w} (hz : z ∈ interior patch) (hw : w ∈ patch)
      (h : p i z = p j w) : i = j ∧ z = w
  bounded_iff (n) : M.Bounded n ↔
    ∀ a : Edge ι, Set.ncard {e : Edge ι | p a.1 (corner a.2) = p e.1 (corner e.2)} ≤ n
  topology {x} {P : S → Prop} :
    (∀ᶠ y in 𝓝 x, P y) ↔ ∀ i, ∀ z ∈ patch, p i z = x → ∀ᶠ w in 𝓝[patch] z, P (p i w)
  interior_open (i) {s} (hs : IsOpen s) (h : s ⊆ patch) : IsOpen (p i '' s)
  compact : CompactSpace S
  corners {a b} (ha : atCorner a) :
    M.Rel a b ↔ Relation.ReflTransGen (touches M) a b
  bounded : ∃ n, M.Bounded n
  desc {Y : Type u} {f : ι → ℂ → Y} (hf : M.Fits f) :
    ∃ F, ∀ i, EqOn (F ∘ p i) (f i) patch

  metric {r} (hr : 0 < r) : ∃ m : MetricSpace S,
    m.dist = tread p r ∧ m.toUniformSpace.toTopologicalSpace = t
  lip {Y : Type u} [PseudoMetricSpace Y] (f : S → Y) (L) :
    FaceLip L (fun i => f ∘ p i) ↔
      ∀ x y d, Trail p x y d → dist (f x) (f y) ≤ L * d
  ball {x y r s} (h : s ≤ r) : tread p r x y < s ↔ ∃ d, Trail p x y d ∧ d < s
  split {x y d s} (h : Trail p x y d) (hs : s ∈ Icc 0 d) :
    ∃ z, Trail p x z s ∧ Trail p z y (d - s)

  -- Right ↔ equilateral etc. Full chain-length comparisons.
  pace_to_trail {a K} (ha : Aspect a K) {x y d} (h : Pace p a x y d) :
    ∃ s ≤ K * d, Trail p x y s
  trail_to_pace {a K} (ha : Aspect a K) {x y d} (h : Trail p x y d) :
    ∃ s ≤ K * d, Pace p a x y s
  placement {a A} (ha : Aspect a A) {K} (hK : 0 < K)
      {e} (he : Standard M p K e) :
    (∀ z ∈ e.source, ∀ w ∈ e.source,
      (∀ d, Pace p a (e z) (e w) d → dist z w ≤ K * A * d) ∧
      ∀ r > K * A * dist z w, ∃ d < r, Pace p a (e z) (e w) d) ∧
    (∀ x d, Pace p a x (e 0) d → d < (K * A)⁻¹ → x ∈ e.target)
  shapes {Y : Type u} [PseudoMetricSpace Y] (f : ι → ℂ → Y) (L)
      {a K} (ha : Aspect a K) :
    (ShapeLip a L f → FaceLip (L*K) f) ∧ (FaceLip L f → ShapeLip a (L*K) f)
  shape_lip {Y : Type u} [PseudoMetricSpace Y] (f : S → Y) (a L) :
    ShapeLip a L (fun i => f ∘ p i) ↔
      ∀ ⦃x y d⦄, Pace p a x y d → dist (f x) (f y) ≤ L * d

  double_bounded {n} (h : M.Bounded n) : M.double.Bounded (n * 2)
  double {T : Type} [TopologicalSpace T] [T2Space T] {q : ι × Bool → ℂ → T}
      (hq : M.double.Presents q) :
    ∃ F : Bool → S → T,
      (∀ x y, F false x = F true y ↔ x = y ∧ x ∈ seam p M.rim) ∧
      ∀ b,
        (∀ i, EqOn (F b ∘ p i) (q (i,b)) patch) ∧
        IsEmbedding (F b) ∧
        range (F b) = bank q Prod.snd b ∧
        (∀ r x y, tread q r (F b x) (F b y) = tread p r x y) ∧
        ∀ a x y d, Pace p a x y d ↔ Pace q (a ∘ Prod.fst) (F b x) (F b y) d

structure Pins : Prop where
  exists_presents {ι : Type} (M : Mesh ι) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
      (p : ι → ℂ → S), M.Presents p
  mesh {ι S : Type} [Finite ι] [TopologicalSpace S] [T2Space S]
      {M : Mesh ι} {p : ι → ℂ → S} (h : M.Presents p) :
    MeshPins.{u} M p
  reversal {ι : Type} (M : Mesh ι) : M.rev.Rel = M.Rel
  corner_mem (j) : corner j ∈ patch
  side_mem {ι : Type} (M : Mesh ι) (e) (t) (ht : t ∈ Icc (0:ℝ) 1) : M.side e t ∈ patch

  equilateral_unit (j) : dist (equilateral (corner j)) (equilateral (corner (j+1))) = 1
  equilateral_aspect (ι : Type) : Aspect (fun _ : ι => equilateral) 2

  interior_closure : closure (interior patch) = patch
  unique : UniqueDiffOn ℝ patch
  null : MeasureTheory.volume (frontier patch) = 0
  smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : ℂ → F) :
    (ContDiffOn ℝ ∞ f patch ↔ ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f patch) ∧
    (ContDiffOn ℝ ∞ f patch ↔ ContinuousOn f patch ∧ ContDiffOn ℝ ∞ f (interior patch) ∧
      ∀ n, ∃ g, ContinuousOn g patch ∧ EqOn g (iteratedFDeriv ℝ n f) (interior patch))

lemma contDiff_closed_iff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (cv : Convex ℝ s) (h : closure (interior s) = s)
    (hs : UniqueDiffOn ℝ s) (f : E → F) :
    ContDiffOn ℝ ∞ f s ↔ ContinuousOn f s ∧ ContDiffOn ℝ ∞ f (interior s) ∧
        ∀ n, ∃ g, ContinuousOn g s ∧ EqOn g (iteratedFDeriv ℝ n f) (interior s) := by
  constructor
  · intro hf
    have hl (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    refine ⟨hf.continuousOn,hf.mono interior_subset,fun n => ⟨_,
      (hf.ftaylorSeriesWithin hs).cont n (hl n), fun x hx => ?_⟩⟩
    exact iteratedFDerivWithin_eq_iteratedFDeriv hs
      ((hf.of_le (hl n)).contDiffAt (mem_interior_iff_mem_nhds.mp hx)) (interior_subset hx)
  rintro ⟨hc,hf,ext⟩
  choose g hg ge using ext
  have ht := hf.ftaylorSeriesWithin isOpen_interior.uniqueDiffOn
  have glue (n) : EqOn (g n) (fun x => ftaylorSeriesWithin ℝ f (interior s) x n) (interior s) :=
    (ge n).trans (iteratedFDerivWithin_of_isOpen n isOpen_interior).symm
  suffices HasFTaylorSeriesUpToOn ∞ f (fun x n => g n x) s from this.contDiffOn
  refine ⟨?_,fun m hm x hx => ?_,fun m _ => hg m⟩
  · have hi : EqOn (fun x => (g 0 x).curry0) f (interior s) :=
      fun x hx => by dsimp only; rw [glue 0 hx]; exact ht.zero_eq _ hx
    rw [← h]
    have h0 : ContinuousOn (fun x => (g 0 x).curry0) s :=
      (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn (hg 0)
    intro x hx
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact tendsto_nhds_unique_of_eventuallyEq
      ((h0 x (h ▸ hx)).mono interior_subset)
      ((hc x (h ▸ hx)).mono interior_subset)
      (eventually_nhdsWithin_of_forall hi)
  · have hi (y) (hy : y ∈ interior s) :
        HasFDerivAt (g m) (g m.succ y).curryLeft y := by
      rw [glue _ hy]
      exact ((ht.fderivWithin m hm y hy).congr (glue m) (glue m hy)).hasFDerivAt
        (isOpen_interior.mem_nhds hy)
    rw [← h]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hi y hy).differentiableAt.differentiableWithinAt)
      cv.interior isOpen_interior
      (fun y hy => ((hg m) y (h ▸ hy)).mono interior_subset)
    have g' : ContinuousOn (fun y => (g m.succ y).curryLeft) s :=
      (continuousMultilinearCurryLeftEquiv ℝ _ F).continuous.comp_continuousOn (hg m.succ)
    refine ((g' x hx).mono interior_subset).tendsto.congr'
      (eventually_nhdsWithin_of_forall fun y hy => (hi y hy).fderiv.symm)

variable {M : Mesh ι} {a b : ι × ℂ}

private lemma through_corner (ha : atCorner a) (h : M.Stitch a b) :
    atCorner b := by
  cases h with
  | side =>
    obtain ⟨j,e⟩ := ha
    rcases M.corner_eq_side e.symm with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [atCorner]

private lemma touches_iff (ha : atCorner a) :
    M.Rel a b ↔ Relation.ReflTransGen (touches M) a b := by
  constructor
  · rw [Mesh.rel_iff_chain]
    intro h
    suffices atCorner b ∧ Relation.ReflTransGen (touches M) a b from this.2
    induction h with
    | refl => exact ⟨ha,.refl⟩
    | tail _ h ih =>
      have hb := through_corner ih.1 h
      exact ⟨hb,ih.2.tail ⟨ih.1,hb,h⟩⟩
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans h.2.2.rel

private lemma through_pace {κ S T : Type}
    {p : ι → ℂ → S} {q : κ → ℂ → T} {f : ι → κ} {F : S → T}
    (h : Mesh.Threads f p q F)
    {c : Shapes κ} {x y d} (path : Pace p (c ∘ f) x y d) :
    Pace q c (F x) (F y) d := by
  -- cf Threads.trail (Shape version)
  induction path with
  | refl => exact .refl _
  | step i hz hw => rw [h.eq i hz,h.eq i hw]; exact .step _ hz hw
  | trans _ _ ih ik => exact .trans ih ik

private lemma mesh_pins {S : Type} [Finite ι] [TopologicalSpace S] [T2Space S]
    {p : ι → ℂ → S} (hp : M.Presents p) : MeshPins.{u} M p where
  quotientSet := hp.eq_iff
  interiors := hp.eq_of_mem_interior
  topology := hp.eventually_iff
  interior_open := hp.isOpen_image
  compact := hp.compact
  corners := touches_iff
  bounded := ⟨_,M.bounded⟩
  desc := hp.desc
  metric hr := ⟨hp.metric hr,rfl,rfl⟩
  lip _ _ := faceLip_iff
  bounded_iff n := by
    simp_rw [hp.eq_iff (corner_mem _) (corner_mem _)]
    refine ⟨fun h a => h _, fun h a => ?_⟩
    let s := {e : Edge ι | M.Rel a (e.1,corner e.2)}
    rcases s.eq_empty_or_nonempty with e|⟨j,r⟩
    · change s.ncard ≤ n
      simp [e]
    apply le_trans _ (h j)
    exact Set.ncard_le_ncard (fun _ he => Mesh.Rel.trans (Mesh.Rel.symm r) he)
  ball h := ⟨fun g => exists_trail g h, fun ⟨_,t,q⟩ => (t.tread_le _).trans_lt q⟩
  split h hs := h.split hs.1 hs.2
  pace_to_trail ha _ _ _ h := h.trail ha
  trail_to_pace ha _ _ _ h := h.pace ha
  placement ha _ hK _ he := he.placement hK ha
  shapes _ _ _ _ ha := ⟨fun g => g.faceLip ha, fun g => g.shapeLip ha⟩
  shape_lip _ _ _ := shapeLip_iff
  double_bounded h := h.double
  double {T} _ _ {q} hq := by
    obtain ⟨F,-,meet,inj,hF⟩ := hp.double hq
    obtain ⟨G,hG⟩ := hq.desc hp.fits.double
    change Mesh.Threads Prod.fst q p G at hG
    refine ⟨F,fun x y => ⟨?_,?_⟩, fun l => ?_⟩
    · intro h
      obtain rfl := inj _ _ _ _ h
      exact ⟨rfl,(meet x).mp h⟩
    · rintro ⟨rfl,h⟩
      exact (meet x).mpr h
    obtain ⟨t,e,-,dist⟩ := hF l
    refine ⟨t,e,?_,dist,?_⟩
    · ext
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨i,z,hz,rfl⟩ := hp.surj x
        exact ⟨(i,l),rfl,z,hz,(t.eq _ hz).symm⟩
      · rintro ⟨⟨i,s⟩,rfl,z,hz,rfl⟩
        exact ⟨_,t.eq _ hz⟩
    intro a x y d
    refine ⟨through_pace (c := a ∘ Prod.fst) t,fun h => ?_⟩
    have left (x) : G (F l x) = x := by
      obtain ⟨i,z,hz,rfl⟩ := hp.surj x
      rw [t.eq _ hz]
      exact hG.eq _ hz
    simpa only [left] using through_pace hG h

theorem pins : Pins.{u} where
  exists_presents := Mesh.exists_presents
  mesh := mesh_pins
  reversal := Mesh.rel_rev_eq
  corner_mem := corner_mem
  unique := uniqueDiffOn_patch
  side_mem M e _ := M.side_mem e
  equilateral_unit := equilateral_unit
  equilateral_aspect := aspect_equilateral
  interior_closure := closure_interior_patch
  null := null_frontier_patch
  smooth f :=
    ⟨⟨extend_patch, fun ⟨_,h,e⟩ => h.contDiffOn.congr e.symm⟩,
     contDiff_closed_iff convex_patch closure_interior_patch uniqueDiffOn_patch f⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
