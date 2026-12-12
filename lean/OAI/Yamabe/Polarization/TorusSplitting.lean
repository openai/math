module

public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.Tube.Gluing
import OAI.Yamabe.Manifolds.SmoothGroupHom.CoveringHom
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.RoundSphere.BundleClassification
import OAI.Yamabe.Polarization.PuncturedBall
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Lie.OneParameter
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.Tube.Basic

/-!
Trivializing a clutching torus bundle splits a torus-valued transition function into gauges
on the two pieces.
-/

namespace OAI

namespace Yamabe.Polarization

open Manifolds RoundSphere
open Filter Set Topology

variable {ι : Type} [Fintype ι]

local notation "T" => UnitAddTorus ι
open Multiplicative

local instance : SmoothGroup (Multiplicative T) where
  smooth_mul := show Smooth ⊤ (fun p : T × T => p.1 + p.2) from smooth_fst.add_torus smooth_snd
  smooth_inv := show Smooth ⊤ (fun x : T => -x) from smooth_id.neg_torus

private theorem has_cover :
    ∃ p : Multiplicative (ι → ℝ) →G Multiplicative T, p.IsCover := by
  let p : Multiplicative (ι → ℝ) →G Multiplicative T := {
    toFun x := ofAdd (torusQuotient x.toAdd)
    map_one' := congrArg ofAdd torusQuotient_zero
    map_mul' x y := congrArg ofAdd (torusQuotient_add x.toAdd y.toAdd)
    smooth' := smooth_torusQuotient (ι := ι)
  }
  obtain ⟨g, h⟩ : LocalDiffeomorphismAt ⊤ p 1 := localDiffeomorphismAt_torusQuotient (0 : ι → ℝ)
  refine ⟨p, torusQuotient_surjective (ι := ι), g, ?_, h.left, ?_⟩
  · simpa only [map_one] using h.inv_smoothAt
  · simpa only [map_one] using h.right

private theorem clutch {X G : Type} [TopologicalSpace X] [Space X]
    [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
    {u v : Set X} (hu : IsOpen u) (hv : IsOpen v) (huv : ∀ x, x ∈ u ∨ x ∈ v)
    {d : X → G} (hd : SmoothOn ⊤ d (u ∩ v)) :
    ∃ P : Bundle X G, P.Regular ⊤ ∧ P.SmoothFrameOn ⊤ (fun _ => 1) u ∧ P.SmoothFrameOn ⊤ (fun y => (d y)⁻¹) v := by
  let A : Bool → Set X := fun b => cond b v u
  let f (b : Bool) (y : X) := cond b (d y)⁻¹ 1
  have : ∀ x, ∃ b, x ∈ A b := fun x =>
    (huv x).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  choose a ha using this
  have oa (i) : IsOpen (A i) := by cases i <;> assumption
  have hs (i j) : SmoothOn ⊤ (fun y => (f i y)⁻¹ * f j y) (A i ∩ A j) := by
    cases i <;> cases j
    · simp only [inv_mul_cancel]
      exact smoothOn_const
    · simpa [f, A] using hd.ginv
    · rw [inter_comm]
      simpa [f, A] using hd
    · simp only [inv_mul_cancel]
      exact smoothOn_const
  -- Represent the bundle by taking one of the two proposed local frames
  -- at each point (and normalizing to 1 there).
  let P : Bundle X G := ⟨fun x y => f (a x) y * (f (a x) x)⁻¹⟩
  have fo (i) : P.SmoothFrameOn ⊤ (f i) (A i) := by
    intro x hx
    have h : P.SmoothFrameWithin ⊤ (f (a x)) (A i) x := by simp [Bundle.SmoothFrameWithin, P, mul_assoc, smoothWithin_const]
    exact h.iff.mpr (((hs (a x) i).smoothAt (((oa _).inter (oa _)).mem_nhds ⟨ha _, hx⟩)).smoothWithin)
  refine ⟨P, fun x => ?_, fo false, fo true⟩
  exact (Bundle.RegularOn.of_smoothFrameOn (fo (a x)) (by simp [P])).regularAt ((oa _).mem_nhds (ha _))

venue X (Rn 4)
variable [Boundaryless X] {x : X}

omit [MeasurableSpace X] [BorelSpace X] in
/-- Global frame agreeing with any given local frame near a point,
for a group covered by a vector group. -/
private theorem frame_near
    {G : Type} [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : TopologicalSphere X) {p : Multiplicative E →G G} (hp : p.IsCover)
    {P : Bundle X G} (hP : P.Regular ⊤) {u : Set X} {f : X → G}
    (hf : P.SmoothFrameOn ⊤ f u) (hx : u ∈ 𝓝 x) :
    ∃ a : X → G, P.SmoothFrame ⊤ a ∧ a =ᶠ[𝓝 x] f := by
  have ho : IsOpen ({x}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  obtain ⟨g, hg⟩ := ht.frame_compl x hP.regularOn
  obtain ⟨t, htu, htx, hto, hsc, hlpc⟩ := exists_small_ball hx
  have : SimplyConnectedSpace ↥(t ∩ {x}ᶜ) := hsc
  -- Smoothly lift g⁻¹ f on the small punctured ball. `exists_lift_on` gives the
  -- equality globally, in particular even at x (no regularity there required).
  obtain ⟨l, hl, e⟩ := hp.exists_lift_on
    ((hg.mono (inter_subset_right (s := t))).inv_mul (hf.mono (inter_subset_left.trans htu)))
  obtain ⟨χ, hχ, hχt, hχx, -⟩ := HasSmoothBumps.bump (n := ⊤) htx
  let c (y : X) := χ y • (l y).toAdd
  let a (y : X) := g y * p (ofAdd (c y))
  have ax : a =ᶠ[𝓝 x] f := by
    filter_upwards [hχx] with y hy
    change χ y = 1 at hy
    simp [a, c, hy, e]
  refine ⟨a, fun y => ?_, ax⟩
  by_cases hy : y = x
  · subst y
    exact (hf.smoothFrameAt hx).congr_of_eventuallyEq ax
  have hc : SmoothAt ⊤ c y := by
    by_cases h : y ∈ t
    · exact (hχ y).smul (smooth_toAdd.comp_smoothAt
        (hl.smoothAt ((hto.inter ho).mem_nhds ⟨h, hy⟩)))
    · refine (smoothAt_const (y := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hχt y) h)] with z hz
      change χ z = 0 at hz
      simp [c, hz]
  exact (hg.smoothFrameAt (ho.mem_nhds hy)).mul (p.smooth.comp_smoothAt (smooth_ofAdd.comp_smoothAt hc))

omit [MeasurableSpace X] [BorelSpace X] in
private theorem split_transition (ht : TopologicalSphere X)
    {u v : Set X} (hu : IsOpen u) (hv : IsOpen v) (huv : ∀ y, y ∈ u ∨ y ∈ v)
    {d : X → T} (hd : SmoothOn ⊤ d (u ∩ v)) (hx : x ∈ u) :
    ∃ a : X → T, SmoothOn ⊤ a u ∧ SmoothOn ⊤ (fun y => d y + a y) v ∧
      ∀ᶠ y in 𝓝 x, a y = 0 := by
  obtain ⟨p, hp⟩ := has_cover (ι := ι)
  obtain ⟨P, hP, h₀, h₁⟩ := clutch hu hv huv (smooth_ofAdd.comp_smoothOn hd)
  obtain ⟨a, ha, ax⟩ := frame_near ht hp hP h₀ (hu.mem_nhds hx)
  refine ⟨fun y => (a y).toAdd, ?_, ?_, ax⟩
  · change SmoothOn ⊤ a u
    simpa only [inv_one, one_mul] using h₀.inv_mul ha.smoothFrameOn
  · change SmoothOn ⊤ (fun y => ofAdd (d y) * a y) v
    simpa only [Function.comp_apply, inv_inv] using h₁.inv_mul ha.smoothFrameOn

variable {A B : Type} [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Split the torus coordinate on the overlap into smooth torus gauges on the two
pieces, the first defined up to the entire collar and trivial near a prescribed point. -/
public theorem torus_split {g : Glue A B X T}
    (hg : g.Regular) (ht : TopologicalSphere X) (hx : x ∉ range g.right) :
    ∃ a : X → T, ∃ b : B → T,
      SmoothOn ⊤ a (range g.left ∪ g.tube.range) ∧ Smooth ⊤ b ∧
      (∀ᶠ y in 𝓝 x, a y = 0) ∧ ∀ z ∈ g.rightTube.domain, b (g.rightTube.embedding z) - a (g.tube.embedding z) = z.2 := by
  let u := (range g.right)ᶜ ∪ g.tube.range
  let v := (range g.left)ᶜ ∪ g.tube.range
  have hu : IsOpen u := hg.closed_right.isOpen_compl.union hg.tube.isOpen
  have hv : IsOpen v := hg.closed_left.isOpen_compl.union hg.tube.isOpen
  have h : range g.left ∩ range g.right ⊆ g.tube.range :=
    g.inter.symm ▸ g.tube.seam_subset
  have hlu : range g.left ⊆ u := fun y hl => by
    by_cases hr : y ∈ range g.right
    · exact .inr (h ⟨hl, hr⟩)
    · exact .inl hr
  have hrv : range g.right ⊆ v := fun y hr => by
    by_cases hl : y ∈ range g.left
    · exact .inr (h ⟨hl, hr⟩)
    · exact .inl hl
  have hover : u ∩ v ⊆ g.tube.range := by
    intro y hy
    rcases g.cases y with hl | hr
    · exact hy.2.resolve_left (not_not.mpr hl)
    · exact hy.1.resolve_left (not_not.mpr hr)
  let d (y : X) := (g.tube.inv y).2
  have hd : SmoothOn ⊤ d (u ∩ v) := hg.tube.smoothOn_inv.snd.mono hover
  obtain ⟨a, ha, hb, ax⟩ := split_transition ht hu hv
    (fun y => (g.cases y).imp (@hlu y) (@hrv y)) hd (show x ∈ u from .inl hx)
  refine ⟨a, fun r => d (g.right r) + a (g.right r),
    ha.mono (union_subset hlu subset_union_right), fun r => ?_, ax, ?_⟩
  · exact (hb.smoothAt (hv.mem_nhds (hrv (mem_range_self r)))).comp (hg.smooth_right r)
  · intro z hz
    dsimp only
    rw [g.right_emb hz, add_sub_cancel_right]
    exact congrArg Prod.snd (g.tube.inv_embedding (g.rightTube_dom.mp hz).1)

end Yamabe.Polarization

end OAI
