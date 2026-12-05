module

public import OAI.Yamabe.Surgery.Pants.SurfaceModel
public import OAI.Yamabe.Surgery.Pants.SurfaceTopology
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
import OAI.Yamabe.Manifolds.Space.Local
import OAI.Yamabe.Manifolds.Parametric.Basic

namespace OAI

namespace Yamabe.Surgery.Pants

open Manifolds Klein
open Filter Set Topology
open scoped ContDiff

local notation "B" => ℝ × ℝ

variable {a : Pants} {b : Bool} {x : B}

public theorem side_pick (a : Pants) : a ∈ side (pick a) :=
  Classical.choose_spec a.foldHeight_mem

-- Low-level criterion for checking smoothness from coordinate expressions.
-- Rechecking it here keeps the public construction light on dependencies in
-- the general manifold API.
private theorem smoothAt_of_reps {X Y : Type}
    [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y] [Unparameterized Y]
    {f : X → Y} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
      ∃ g : Space.ambient X → Space.ambient Y, ContDiffAt ℝ ∞ g (Space.embedding y y) ∧
        ∀ᶠ z in 𝓝 y, g (Space.embedding y z) = Space.embedding (f y) (f z)) :
    SmoothAt ⊤ f x := by
  rw [smoothAt_iff]
  filter_upwards [h] with y hy
  obtain ⟨hc, g, hg, he⟩ := hy
  refine ⟨hc.continuousWithinAt, ⟨fun _ => Space.parameter (f y),
    Eventually.of_forall (fun _ => continuousAt_const),
    Eventually.of_forall (fun _ => Unparameterized.leaf _ _)⟩, fun k _ => ?_⟩
  refine ⟨fun _ => g, Parametric.of_contDiffNear ?_, he.filter_mono nhdsWithin_le_nhds⟩
  have hk : ContDiffAt ℝ (k : ℕ∞) g (Space.embedding y y) :=
    hg.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  exact hk.eventually (by simp)

public theorem isOpen_panel (b : Bool) : IsOpen (panel b '' W) :=
  isOpen_image_panel b Subset.rfl isOpen_W

public theorem unpanel_panel (b : Bool) (hx : x ∈ W) :
    unpanel b (panel b x) = x :=
  (injOn_panel b).leftInvOn_invFunOn hx

public theorem panel_unpanel (ha : a ∈ panel b '' W) :
    panel b (unpanel b a) = a := by
  obtain ⟨x, hx, rfl⟩ := ha
  rw [unpanel_panel b hx]

public theorem unpanel_mem (ha : a ∈ panel b '' W) : unpanel b a ∈ W := by
  obtain ⟨x, hx, rfl⟩ := ha
  rwa [unpanel_panel b hx]

public theorem continuousAt_unpanel (ha : a ∈ panel b '' W) :
    ContinuousAt (unpanel b) a := by
  intro t ht
  obtain ⟨s, hst, ho, ha'⟩ := mem_nhds_iff.mp ht
  have h := isOpen_image_panel b inter_subset_left (isOpen_W.inter ho)
  show (unpanel b) ⁻¹' t ∈ 𝓝 a
  refine mem_of_superset (h.mem_nhds ⟨_, ⟨unpanel_mem ha, ha'⟩, panel_unpanel ha⟩) ?_
  rintro _ ⟨x, ⟨hx, hs⟩, rfl⟩
  rw [mem_preimage, unpanel_panel b hx]
  exact hst hs

public theorem panel_pick_coordinate (a : Pants) : panel (pick a) a.coordinate = a :=
  panel_pt (side_pick a)

public theorem mem_panel_pick (a : Pants) : a ∈ panel (pick a) '' W :=
  ⟨_, half_subset_W a.coordinate_mem, panel_pick_coordinate a⟩

public theorem unpanel_pick (a : Pants) : unpanel (pick a) a = a.coordinate :=
  calc
    _ = unpanel (pick a) (panel (pick a) a.coordinate) := by rw [panel_pick_coordinate]
    _ = _ := unpanel_panel _ (half_subset_W a.coordinate_mem)

public theorem coord_self (a : Pants) : coord a a = a.coordinate := unpanel_pick a

private theorem emb_eq (a : Pants) : Space.embedding a = unpanel (pick a) :=
  ite_eq_left (continuousAt_unpanel (mem_panel_pick a))

/-- Overlap map between two panel charts, at any point of the overlap, is
smooth: locally one of the three reflections or identity. -/
public theorem contDiffAt_change (b c : Bool) (hx : x ∈ W)
    (ha : panel b x ∈ panel c '' W) :
    ContDiffAt ℝ ∞ (unpanel c ∘ panel b) x := by
  by_cases h : b = c
  · subst c
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isOpen_W.mem_nhds hx] with _ hy using unpanel_panel b hy
  obtain ⟨_, hy, he⟩ := ha
  obtain ⟨i, hi, _⟩ := panel_overlap h hx hy he.symm
  have hd := W_subset_D hx
  apply (contDiffAt_reflect i hd).congr_of_eventuallyEq
  filter_upwards [isOpen_W.mem_nhds hx,
    (contDiffAt_toSeam i hd).continuousAt.fst.eventually (gt_mem_nhds hi)] with z hz hiz
  have hbc : (!c) = b := by revert h; cases b <;> cases c <;> decide
  rw [Function.comp_apply, ← hbc, ← panel_reflect c hz hiz,
    unpanel_panel c (reflect_mem_W hz hiz)]

public theorem smoothAt_panel (b : Bool) (hx : x ∈ W) : SmoothAt ⊤ (panel b) x := by
  apply smoothAt_of_reps
  filter_upwards [isOpen_W.mem_nhds hx] with y hy
  rw [emb_eq (panel b y)]
  exact ⟨(continuousOn_panel b).continuousAt (isOpen_W.mem_nhds hy),
    unpanel (pick (panel b y)) ∘ panel b,
    contDiffAt_change _ _ hy (mem_panel_pick _),
    Eventually.of_forall fun _ => rfl⟩

public theorem smoothAt_unpanel (ha : a ∈ panel b '' W) : SmoothAt ⊤ (unpanel b) a := by
  apply smoothAt_of_reps
  filter_upwards [(isOpen_panel b).mem_nhds ha] with y hy
  rw [emb_eq y]
  have hm := mem_panel_pick y
  refine ⟨continuousAt_unpanel hy, unpanel b ∘ panel (pick y),
    contDiffAt_change _ _ (unpanel_mem hm) (by rwa [panel_unpanel hm]), ?_⟩
  filter_upwards [(isOpen_panel _).mem_nhds hm] with z hz
  rw [Function.comp_apply, panel_unpanel hz]
  rfl

public theorem invLocalDiffeomorphismAt_panel (b : Bool) (hx : x ∈ W) :
    LocalInverseAt ⊤ (panel b) (unpanel b) x where
  smoothAt := smoothAt_panel b hx
  inv_smoothAt := smoothAt_unpanel ⟨x, hx, rfl⟩
  left := (isOpen_W.eventually_mem hx).mono (fun _ => unpanel_panel b)
  right := ((isOpen_panel b).eventually_mem ⟨x, hx, rfl⟩).mono (fun _ => panel_unpanel)

public theorem localDiffeomorphismAt_panel (b : Bool) (hx : x ∈ W) :
    LocalDiffeomorphismAt ⊤ (panel b) x :=
  ⟨_, invLocalDiffeomorphismAt_panel b hx⟩

public theorem smooth_symm (σ : Equiv.Perm (Fin 3)) (f : Bool) : Smooth ⊤ (symm σ f) := by
  intro a
  apply smoothAt_of_reps
  apply Eventually.of_forall
  intro y
  rw [emb_eq y, emb_eq (symm σ f y)]
  let b := pick y
  let c := pick (symm σ f y)
  have hm : y ∈ panel b '' W := mem_panel_pick y
  have hw := unpanel_mem hm
  have hc := contDiffAt_change (xor f b) c ((sym_mem_W σ _).mpr hw)
    (by rw [← symm_panel _ _ _ hw, panel_unpanel hm]; exact mem_panel_pick _)
  refine ⟨(continuous_symm σ f).continuousAt, _,
    hc.comp _ (contDiff_sym σ).contDiffAt, ?_⟩
  filter_upwards [(isOpen_panel _).mem_nhds hm] with z hz
  rw [Function.comp_apply, Function.comp_apply, ← symm_panel _ _ _ (unpanel_mem hz),
    panel_unpanel hz]

public theorem csrc_eq (a : Pants) : chartSource a = panel (pick a) '' W := by
  ext z
  open Classical in
    change (if z ∈ panel (pick a) '' W then z else a) = z ↔ _
  constructor
  · split
    · exact fun _ => by assumption
    · rintro rfl
      exact mem_panel_pick _
  · exact fun h => ite_eq_left h

private theorem ctgt_aux (a z : Pants) : coord a '' (chartSource a ∩ leafSet z) = W := by
  rw [csrc_eq]
  apply subset_antisymm
  · rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
    exact unpanel_mem hy
  · exact fun x hx => ⟨panel (pick a) x, ⟨⟨x, hx, rfl⟩, rfl⟩, unpanel_panel _ hx⟩

public theorem ctgt_eq (a : Pants) : leafTarget a = W := ctgt_aux a a

private theorem smoothAt_cback (a : Pants)
    {z : Param (Space.parameters Pants) × B} (hz : z.2 ∈ W) :
    SmoothAt ⊤ (chartInverse a) z := by
  let b := pick a
  change SmoothAt ⊤ (panel b ∘ Prod.snd) z
  apply smoothAt_of_reps
  filter_upwards [continuousAt_snd.eventually (isOpen_W.eventually_mem hz)] with y hy
  rw [emb_eq ((panel b ∘ Prod.snd) y)]
  have hc := contDiffAt_change b _ hy (mem_panel_pick _)
  exact ⟨((continuousOn_panel b).continuousAt (isOpen_W.mem_nhds hy)).comp continuousAt_snd,
    (unpanel (pick (panel b y.2)) ∘ panel b) ∘ Prod.snd,
    hc.comp ((PUnit.unit, y.2) : PUnit × B) (contDiffAt_snd (E := PUnit)),
    Eventually.of_forall fun _ => rfl⟩

public instance : RegularModel Pants ⊤ where
  mem a := by rw [csrc_eq]; exact mem_panel_pick a
  isOpen a := by rw [csrc_eq]; exact isOpen_panel _
  leftInv a := by rw [csrc_eq]; exact fun _ hy => panel_unpanel hy
  smoothOn_coord a := by rw [csrc_eq]; exact fun _ hy => (smoothAt_unpanel hy).smoothWithin
  smoothOn_chartInverse a := by
    rintro _ ⟨y, hy, rfl⟩
    rw [csrc_eq] at hy
    exact (smoothAt_cback a (unpanel_mem hy)).smoothWithin
  uniqueDiff a z := by rw [ctgt_aux]; exact isOpen_W.uniqueDiffOn
  denseInterior a z := by rw [ctgt_aux, isOpen_W.interior_eq]; exact subset_closure

public instance : Boundaryless Pants :=
  ⟨fun a => by
    rw [Inside, ctgt_eq, coord_self]
    exact isOpen_W.mem_nhds (half_subset_W a.coordinate_mem)⟩

end Yamabe.Surgery.Pants

end OAI
