module
public import OAI.Yamabe.Surgery.BlockGeometry.Germs
public import OAI.Yamabe.Surgery.CalibrationFamilies
public import OAI.Yamabe.Surgery.CalibrationPoint
public import OAI.Yamabe.Manifolds.AtlasLocalDifferential
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Surgery.ToricCorner.FormsCalibrationRegularity
public import OAI.Yamabe.Surgery.ToricCorner.FormsCalibrationBounds
public import OAI.Yamabe.Surgery.ToricCorner.Geometry
public import OAI.Yamabe.Surgery.ToricLabels
public import OAI.Yamabe.Surgery.ToricCorner.LabelLemmas
public import OAI.Yamabe.Manifolds.ProductModel
public import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
public import OAI.Yamabe.Surgery.ProductGeometry.CollarsProperties

namespace OAI

/-!
# Recipes on the limiting strata of the blocks

 Here we set up the pullback formalism
for germs of recipes, and the recipes in toric rectangles.
We also describe the strata and charts of interest, culminating in:

* `Parameters`: fixed choices, including toric data with shrinking overlap
  cutoff, and with the thick seam panels.
* `Parameters.formula`: our prescription by stratum.
* `Assembled`: what it means for a graded family of recipes to realize this
  prescription at all strata. In the next module we verify such a realization
  exists, by gluing.
-/

@[expose] public noncomputable section
namespace Yamabe.Surgery.BlockGeometry

open Set Filter Topology
open Manifolds hiding pullForm
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

/-!
## Pulling recipe germs
-/

section

/-- A path of recipes as D varies. -/
abbrev CalibrationField (X : Type) {E : Type} [TopologicalSpace X] [Space X]
    [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ → X → SignedCalibration E

/-- A sheet for each depth parameter R. -/
abbrev CalibrationFamily (X : Type) {E : Type} [TopologicalSpace X] [Space X]
    [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ → CalibrationField X

variable
  {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z G : Type} [TopologicalSpace Z] [Space Z] [Model Z G]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A H : Type} [TopologicalSpace A] [Space A] [Model A H]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : X} {K : Set X} {L : Set Y}
  {f : X → Y} {g : Y → Z}

def along (f : X → Y) (v : CalibrationFamily Y) : CalibrationFamily X :=
  fun R => SignedCalibration.pullFamily f (v R)

def markSign (s : ℤ) (v : CalibrationField X) : CalibrationField X :=
  fun D x => (v D x).signed s

section pull
open SignedCalibration (pullFamily pullField)

theorem Same.pull {u v : CalibrationField Y} (h : Same (f x) u v) (hf : ContinuousAt f x) :
    Same x (pullFamily f u) (pullFamily f v) :=
  (hf.eventually h).mono fun y h D => congrArg (SignedCalibration.pull (diff f y)) (h D)

theorem Same.sign {u v : CalibrationField X} (h : Same x u v) (s : ℤ) :
    Same x (markSign s u) (markSign s v) :=
  Eventually.mono h fun _ h D => congrArg (SignedCalibration.signed s) (h D)

variable [RegularModel X ⊤] [RegularModel Y ⊤] [RegularModel Z ⊤] [RegularModel A ⊤]

theorem invertible_diff (hf : LocalDiffeomorphismAt ⊤ f x) : (diff f x).IsInvertible :=
  ⟨(hf.of_le le_top).diffEquiv, rfl⟩

theorem same_of_pull (hf : LocalDiffeomorphismAt ⊤ f x) {u v : CalibrationField Y}
    (h : Same x (pullFamily f u) (pullFamily f v)) : Same (f x) u v := by
  rw [Same, ← hf.map_nhds_eq, eventually_map]
  filter_upwards [hf.eventually, h] with y hy h D
  exact SignedCalibration.pull_injective (invertible_diff hy) (h D)

omit [RegularModel Y ⊤] in
theorem pull_congr {f' : X → Y} (v : CalibrationField Y) (h : f =ᶠ[𝓝 x] f') :
    Same x (pullFamily f v) (pullFamily f' v) := by
  unfold Same
  filter_upwards [h.eventuallyEq_nhds] with y hy D
  rw [pullFamily, pullFamily, pullField, pullField, diff_congr hy, hy.self_of_nhds]

theorem pull_pull (v : CalibrationField Z) (hf : SmoothAt ⊤ f x) (hg : SmoothAt ⊤ g (f x)) :
    Same x (pullFamily f (pullFamily g v)) (pullFamily (g ∘ f) v) := by
  unfold Same
  filter_upwards [hf.eventually, hf.continuousAt.eventually hg.eventually] with y hf hg D
  unfold pullFamily pullField
  rw [diff_comp (hg.of_le le_top) (hf.of_le le_top), SignedCalibration.pull_comp]
  rfl

theorem pull_back {b : Y → X} (u : CalibrationField X) (hf : LocalInverseAt ⊤ f b x) :
    Same x (pullFamily f (pullFamily b u)) u := by
  apply (pull_pull u hf.smoothAt hf.symm.smoothAt).trans
  apply (pull_congr u (f' := id) hf.left).trans
  exact Eventually.of_forall fun y D => by
    rw [pullFamily, pullField, diff_id, SignedCalibration.pull_id, id]

/-- Transfer a signed fit through a commutative square. -/
theorem fit_via {g : Z → A} {k : X → Z} {t : Y → A} {s : ℤ}
    {u : CalibrationField X} {v : CalibrationField Z} {a : CalibrationField Y} {b : CalibrationField A}
    (hf : LocalDiffeomorphismAt ⊤ f x) (hk : SmoothAt ⊤ k x)
    (hg : SmoothAt ⊤ g (k x)) (ht : SmoothAt ⊤ t (f x))
    (sq : t ∘ f =ᶠ[𝓝 x] g ∘ k)
    (hu : Same x (pullFamily f a) u)
    (hv : Same (k x) (pullFamily g b) v)
    (fit : Same x (pullFamily k v) (markSign s u)) :
    Same (f x) (pullFamily t b) (markSign s a) := by
  apply same_of_pull hf
  apply (pull_pull b hf.smoothAt ht).trans
  apply (pull_congr b sq).trans
  apply (pull_pull b hk hg).symm.trans
  apply (hv.pull hk.continuousAt).trans
  apply fit.trans
  apply (hu.symm.sign s).trans
  exact Eventually.of_forall fun _ _ => (SignedCalibration.pull_signed ..).symm

omit [RegularModel X ⊤] [RegularModel Y ⊤] in
theorem Agrees.pull {u v : CalibrationFamily Y} (h : Agrees L (f x) u v)
    (hf : SmoothAt ⊤ f x) (hl : ∀ᶠ y in 𝓝 x, y ∈ K → f y ∈ L) :
    Agrees K x (along f u) (along f v) := by
  unfold Agrees
  filter_upwards [on_map hf.continuousAt hl h.ev, space hf.eventually] with t ht hf
  exact ht.pull hf.continuousAt

theorem agree_of_pull {u v : CalibrationFamily Y} (hf : LocalDiffeomorphismAt ⊤ f x)
    (hl : ∀ᶠ y in 𝓝 x, f y ∈ L → y ∈ K)
    (h : Agrees K x (along f u) (along f v)) :
    Agrees L (f x) u v := by
  unfold Agrees
  apply via hf.map_nhds_eq hl
  filter_upwards [space hf.eventually, h.ev] with t hf h
  exact same_of_pull hf h

theorem along_along (v : CalibrationFamily Z) (hf : SmoothAt ⊤ f x) (hg : SmoothAt ⊤ g (f x)) :
    Agrees K x (along f (along g v)) (along (g ∘ f) v) := by
  unfold Agrees
  filter_upwards [space hf.eventually, space (hf.continuousAt.eventually hg.eventually)]
    with t hf hg
  exact pull_pull _ hf hg

omit [RegularModel Y ⊤] in
theorem along_congr {f' : X → Y} (v : CalibrationFamily Y) (h : f =ᶠ[𝓝 x] f') :
    Agrees K x (along f v) (along f' v) := by
  unfold Agrees
  filter_upwards [space h.eventuallyEq_nhds] with t h
  exact pull_congr _ h

theorem along_back {b : Y → X} (u : CalibrationFamily X) (hf : LocalInverseAt ⊤ f b x) :
    Agrees K x (along f (along b u)) u := by
  unfold Agrees
  filter_upwards [space hf.eventually] with t hf
  exact pull_back _ hf

/-- Pull a limiting agreement question into coordinates. -/
theorem agree_chart {b : Y → X} {u : CalibrationFamily X} {v : CalibrationFamily Y}
    (hf : LocalInverseAt ⊤ f b x) (hl : ∀ᶠ y in 𝓝 x, f y ∈ L ↔ y ∈ K) :
    Agrees L (f x) (along b u) v ↔ Agrees K x u (along f v) :=
  ⟨fun h => (along_back u hf).symm.trans (h.pull hf.smoothAt (hl.mono fun _ => Iff.mpr)),
    fun h => agree_of_pull hf.localDiffeomorphismAt (hl.mono fun _ => Iff.mp) ((along_back u hf).trans h)⟩

end pull

end

section

open scoped Matrix ContDiff
open SignedCalibration (pullFamily)
open ToricCorner (momentum momentumComponent angularComponent)

abbrev SectorFamily := ToricCorner.Sector → ℝ → ToricCorner.Vec → ToricCorner.MetricCoefficients

def toric (f : SectorFamily) (a : ToricCorner.Sector) : CalibrationField CornerCoord :=
  fun D z => ToricCorner.signedCalibration (f a D) (momentum z)

/-- Quadrant. -/
def quad : Set CornerCoord := {z | 0 ≤ z.1.1 ∧ 0 ≤ z.2.1}

theorem swap_quad {z : CornerCoord} (hz : z ∈ quad) : z.swap ∈ quad :=
  ⟨hz.2, hz.1⟩

theorem corner_swap_diff (z : CornerCoord) :
    diff (Prod.swap : CornerCoord → CornerCoord) z =
      (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _) := by
  change diff (fun z : CornerCoord => (z.2, z.1)) _ = _
  rw [diff_prodMk smoothAt_snd smoothAt_fst, diff_prod1, diff_prod2]

section transitions

/-- A transition on the momentum-angle coordinates; affine in the angles. -/
structure Affine (M : ToricCorner.Mat) (k : ℤ) (g : CornerCoord → CornerCoord) : Prop where
  unit : k = 1 ∨ k = -1
  det : M.det ≠ 0
  smooth : Smooth ⊤ g
  pos (z) : momentum (g z) = M *ᵥ momentum z
  radial (z v) : momentumComponent (diff g z v) = M *ᵥ momentumComponent v
  angle (z v) : Mᵀ *ᵥ angularComponent (diff g z v) = k • angularComponent v

theorem affine_swap : Affine ToricCorner.switch 1 Prod.swap where
  unit := .inl rfl
  det := by simp
  smooth := fun _ => LocalDiffeomorphismAt.swap.smoothAt
  pos z := by ext i; fin_cases i <;> simp [momentum]
  radial z v := by
    rw [corner_swap_diff]
    change momentumComponent v.swap = _
    ext i; fin_cases i <;> simp [momentumComponent]
  angle z v := by
    have e : ToricCorner.switchᵀ = ToricCorner.switch := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [corner_swap_diff, one_smul, e]
    change ToricCorner.switch *ᵥ angularComponent v.swap = _
    ext i; fin_cases i <;> simp [angularComponent]

variable {C S R ε δ : ℝ} {f : SectorFamily} {a b : ToricCorner.Sector} {z : CornerCoord}

theorem toric_change (hf : ToricCorner.SectorConditions C S R ε δ f)
    {M : ToricCorner.Mat} {k : ℤ} {g : CornerCoord → CornerCoord}
    (hg : Affine M k g)
    (hb : b.Valid) (hz : g z ∈ quad)
    (he : ∀ᶠ p in 𝓝 (momentum z), ∀ D, f a D p = ToricCorner.pullCoord M (f b D) p) :
    Same z (pullFamily g (toric f b)) (markSign k (toric f a)) := by
  have reg := hf.regular hb (p := momentum (g z)) hz.1 hz.2
  unfold Same
  filter_upwards [
    (ToricCorner.continuous_momentum.tendsto z).eventually (eventually_eventually_nhds.mpr he),
    (hg.smooth z).continuousAt.eventually ((ToricCorner.continuous_momentum.tendsto _).eventually reg)
  ] with y he reg D
  have he' : f a D =ᶠ[𝓝 (momentum y)] ToricCorner.pullCoord M (f b D) :=
    he.mono fun _ h => h D
  rw [SignedCalibration.pullFamily, SignedCalibration.pullField, markSign, toric, toric, ToricCorner.signedCalibration_congr he', hg.pos]
  rw [hg.pos] at reg
  have diffable : DifferentiableAt ℝ (f b D) (M *ᵥ momentum y) :=
    ((reg D).2.differentiableAt (by simp)).comp _
      (differentiableAt_const D |>.prodMk differentiableAt_id)
  rcases hg.unit with hk|hk
  · subst k
    rw [SignedCalibration.signed_one, ToricCorner.signedCalibration_pull hg.det diffable (reg D).1 _ (hg.radial y)
        (fun v => by rw [hg.angle, one_smul])]
  · subst k
    rw [SignedCalibration.signed_neg_one, ToricCorner.signedCalibration_flip_pull hg.det diffable (reg D).1 _ (hg.radial y)
        (fun v => by rw [hg.angle, neg_one_smul]), SignedCalibration.flip_flip]

theorem toric_swap (hf : ToricCorner.SectorConditions C S R ε δ f) (ha : a.Valid) (hz : z ∈ quad) :
    Same z (toric f a) (pullFamily Prod.swap (toric f a.swap)) := by
  have h := toric_change hf affine_swap ha.swap (swap_quad hz) (hf.swap ha hz.1 hz.2)
  exact h.symm

def crossed (s : Sector) (z : CornerCoord) : CornerCoord :=
  (s.turn z).swap

theorem crossed_quad (s : Sector) (hx : z.1.1 = 0) (hy : 0 ≤ z.2.1) :
    crossed s z ∈ quad := by
  simpa [crossed, quad, Sector.turn, hx] using hy

theorem toric_turn (hf : ToricCorner.SectorConditions C S R ε δ f) (s : Sector)
    (hg : Affine s.ray.seam.bend.cross s.edge.sign (crossed s))
    (hx : z.1.1 = 0) (hy : 0 ≤ z.2.1) :
    Same z (pullFamily s.turn (toric f s.next.toricLabel))
      (markSign s.edge.sign (toric f s.toricLabel)) := by
  have hquad := crossed_quad s hx hy
  have hv := s.next.valid_toricLabel.swap
  have h : Same z (pullFamily (crossed s) (toric f s.next.toricLabel.swap))
      (markSign s.edge.sign (toric f s.toricLabel)) :=
    toric_change hf hg hv hquad (hf.fits s.valid_toricLabel hv s.fits_toricLabel hx hy)
  have h' := toric_swap hf hv hquad
  rw [ToricCorner.Sector.swap_swap] at h'
  change Same z (pullFamily (Prod.swap ∘ crossed s) _) _
  apply (pull_pull _ (hg.smooth z) LocalDiffeomorphismAt.swap.smoothAt).symm.trans
  exact (h'.symm.pull (hg.smooth z).continuousAt).trans h

end transitions

variable {C S R ε δ : ℝ} {f : SectorFamily} {a : ToricCorner.Sector} {z : CornerCoord}

theorem toric_plain (hf : ToricCorner.SectorConditions C S R ε δ f) (ha : a.Valid)
    (hz : z ∈ quad)
    (edge : δ ≤ z.2.1 ∨ (a.x.pace = .special ∧ ToricCorner.thin R (0.55*S) ≤ z.2.1)) :
    Same z (toric f a)
      (fun _ y => ToricCorner.signedCalibration (a.x.seam.plain (a.x.pace.base S R)) (momentum y)) := by
  have hp := hf.plain ha (p := momentum z) hz.1 hz.2 edge
  unfold Same
  filter_upwards [(ToricCorner.continuous_momentum.tendsto z).eventually
    (eventually_eventually_nhds.mpr hp)] with y h D
  exact ToricCorner.signedCalibration_congr (h.mono fun _ h => h D)

/-! ### Regularity and bounds -/

theorem toric_regular (hf : ToricCorner.SectorConditions C S R ε δ f) (ha : a.Valid)
    (hz : z ∈ quad) (D : ℝ) :
    SignedCalibration.RegularAt (toric f a) D z :=
  ⟨_, _, _, ToricCorner.signedCalibration_shows (hf.point D ha hz.1 hz.2).smooth
    (((continuous_snd.tendsto (D, momentum z)).eventually (hf.regular ha hz.1 hz.2)).mono
      fun _ h => (h _).1)⟩

theorem toric_area (hf : ToricCorner.SectorConditions C S R ε δ f) (ha : a.Valid)
    (hz : z ∈ quad) (D : ℝ) :
    (toric f a D z).area = productArea ProductGeometry.Cyl.area ProductGeometry.Cyl.area :=
  ToricCorner.signedCalibration_area (hf.point D ha hz.1 hz.2).good

theorem toric_bound (hf : ToricCorner.SectorConditions C S R ε δ f) (ha : a.Valid)
    (hz : z ∈ quad) (D : ℝ) (hC : 1 ≤ C) :
    (toric f a D z).Bound (40000*C) (40000*C) := by
  have h := hf.point D ha (p := momentum z) hz.1 hz.2
  have hp := h.curl_le
  have hq := h.defect_le
  have hbig : C ≤ 40000*C := by linarith
  unfold toric
  refine ⟨⟨?_, h.weight_upper.trans hbig⟩,
    (ToricCorner.signedCalibration_tau_bare h.good).trans ?_, (ToricCorner.signedCalibration_tau_norm h.good).trans ?_,
    (ToricCorner.signedCalibration_tau_p h.good).trans ?_⟩
  · exact (inv_anti₀ (zero_lt_one.trans_le hC) hbig).trans h.weight_lower
  · linarith [h.grad_le]
  · linarith
  · linarith

theorem toric_cost_fst (hf : ToricCorner.SectorConditions C S R ε δ f) (ha : a.Valid)
    (hz : z ∈ quad) (D : ℝ) (hC : 1 ≤ C) (hx : z.1.1 ≤ 1) (v : ℝ × ℝ) :
    z.1.1 ^ 2 * (toric f a D z).metric (v, 0) (v, 0) ≤ (2*C) * ‖v‖ ^ 2 := by
  have h := hf.point D ha (p := momentum z) hz.1 hz.2
  rw [toric, ToricCorner.signedCalibration_g_fst h.good, mul_add, ← mul_assoc, ← mul_assoc]
  have hc : 0 ≤ C := by linarith
  have hx' : z.1.1 ^ 2 ≤ 1 := by nlinarith [hz.1]
  rw [two_mul, add_mul]
  apply add_le_add
  · refine mul_le_mul ?_ ?_ (sq_nonneg _) hc
    · rw [mul_comm]; exact h.radial
    · exact sq_le_sq.mpr (by simpa using norm_fst_le v)
  · refine mul_le_mul ?_ ?_ (sq_nonneg _) hc
    · exact (mul_le_mul_of_nonneg_left (h.angle hx) (sq_nonneg _)).trans
        (mul_le_of_le_one_left hc hx')
    · exact sq_le_sq.mpr (by simpa using norm_snd_le v)

theorem toric_cost_snd (hf : ToricCorner.SectorConditions C S R ε δ f) (ha : a.Valid)
    (hz : z ∈ quad) (D : ℝ) (hC : 1 ≤ C) (hy : z.2.1 ≤ 1) (v : ℝ × ℝ) :
    z.2.1 ^ 2 * (toric f a D z).metric (0, v) (0, v) ≤ (2*C) * ‖v‖ ^ 2 := by
  rw [(toric_swap hf ha hz).eq D, pullFamily, SignedCalibration.pullField, corner_swap_diff]
  exact toric_cost_fst hf ha.swap (swap_quad hz) D hC hy v

end

/-!
## Strata and edge charts
-/

section

open BlockPoint
open Klein (width)
open CornerCoord (box)

/-- One edge label (in the raw blocks, not the glued manifold). -/
inductive Edge
| first (e : Seam)
| second (e : Seam)

/-- Collar coordinates for the closed blocks. -/
def half : Set CollarProduct := {x | 0 ≤ x.1.1 ∧ x.2 ∈ Pants.core}

namespace Edge

def map : Edge → CollarProduct → BlockPoint
  | .first e => firstMap e
  | .second e => secondMap e

def get : Edge → BlockPoint → CollarProduct
  | .first e => firstGet e
  | .second e => secondGet e

/-- Oriented seam of either edge. -/
def cut : Edge → Seam
  | .first e => e
  | .second e => e.source

theorem chart (E : Edge) {x : CollarProduct} (hx : |x.1.1| < width) :
    LocalInverseAt ⊤ E.map E.get x := by
  cases E
  · exact invLocalDiffeomorphismAt_firstMap _ hx
  · exact invLocalDiffeomorphismAt_secondMap _ hx

theorem hit (E : Edge) {x : CollarProduct} (hx : |x.1.1| < width) :
    E.map x ∈ core ↔ x ∈ half := by
  cases E
  · exact firstMap_mem_core _ hx
  · exact secondMap_mem_core _ hx

theorem open_hit (E : Edge) {x : CollarProduct} (hx : |x.1.1| < width) :
    E.map x ∈ interior core ↔ 0 < x.1.1 ∧ x.2 ∈ interior Pants.core := by
  cases E
  · exact firstMap_mem_interior _ hx
  · exact secondMap_mem_interior _ hx

end Edge

theorem width_pos : 0 < width := by norm_num [width]

theorem width_zero {a : ℝ} (ha : a = 0) : |a| < width := by
  rw [ha, abs_zero]
  exact width_pos

theorem around_face {x : CollarProduct} {r : ℝ} (hx : |x.1.1| < r) :
    ∀ᶠ y in 𝓝 x, |y.1.1| < r :=
  (continuous_fst.fst.abs.tendsto x).eventually (gt_mem_nhds hx)

theorem around_box {z : CornerCoord} {r : ℝ} (hz : z ∈ box r) :
    ∀ᶠ y in 𝓝 z, y ∈ box r :=
  ((continuous_fst.fst.abs.tendsto z).eventually (gt_mem_nhds hz.1)).and
    ((continuous_snd.fst.abs.tendsto z).eventually (gt_mem_nhds hz.2))

theorem Edge.maps (E : Edge) {x : CollarProduct} (hx : |x.1.1| < width) :
    ∀ᶠ y in 𝓝 x, E.map y ∈ core ↔ y ∈ half :=
  (around_face hx).mono fun _ => E.hit

theorem sector_maps (s : Sector) {z : CornerCoord} (hz : z ∈ box width) :
    ∀ᶠ y in 𝓝 z, sectorMap s y ∈ core ↔ y ∈ quad :=
  (around_box hz).mono fun _ => sectorMap_mem_core s

/-! ### Classification -/

inductive Stratum
| bulk
| edge (e : Edge)
| tip (s : Sector)

open Classical in
def part (z : BlockPoint) : Stratum :=
  if h : ∃ e, z ∈ firstFace e then
    if k : ∃ e, z ∈ secondFace e then .tip ⟨h.choose, k.choose.cuff⟩
    else .edge (.first h.choose)
  else if k : ∃ e, z ∈ secondFace e then .edge (.second k.choose)
  else .bulk

theorem part_bulk {z : BlockPoint} (hz : z ∈ interior core) : part z = .bulk := by
  have h : z ∉ frontier core := by
    rw [isClosed_core.frontier_eq]
    exact fun h => h.2 hz
  rw [BlockPoint.mem_frontier, not_or] at h
  rw [part, dite_eq_right h.1, dite_eq_right h.2]

theorem part_first {e : Seam} {z : BlockPoint} (hz : z ∈ firstSingle e) :
    part z = .edge (.first e) := by
  obtain ⟨he, hn⟩ := mem_firstSingle_iff.mp hz
  have h : ∃ i, z ∈ firstFace i := ⟨e, he⟩
  rw [part, dite_eq_left h, dite_eq_right (not_exists.mpr hn),
    firstFace_unique h.choose_spec he]

theorem part_second {e : Seam} {z : BlockPoint} (hz : z ∈ secondSingle e) :
    part z = .edge (.second e) := by
  obtain ⟨he, hn⟩ := mem_secondSingle_iff.mp hz
  have h : ∃ i, z ∈ secondFace i := ⟨e, he⟩
  rw [part, dite_eq_right (not_exists.mpr hn), dite_eq_left h, secondFace_unique h.choose_spec he]

theorem part_edge (E : Edge) {x : CollarProduct} (h : x.1.1 = 0) (hx : x.2 ∈ interior Pants.core) :
    part (E.map x) = .edge E := by
  cases E
  · exact part_first (firstMap_mem_firstSingle _ h hx)
  · exact part_second (secondMap_mem_secondSingle _ h hx)

theorem part_tip (s : Sector) {z : CornerCoord} (hz : z.OnCore) :
    part (sectorMap s z) = .tip s := by
  obtain ⟨h, k⟩ := sectorMap_onCore s hz
  have a : ∃ e, sectorMap s z ∈ firstFace e := ⟨_, h⟩
  have b : ∃ e, sectorMap s z ∈ secondFace e := ⟨_, k⟩
  rw [part, dite_eq_left a, dite_eq_left b, firstFace_unique a.choose_spec h,
    secondFace_unique b.choose_spec k]
  rfl

theorem by_stratum {P : BlockPoint → Prop}
    (bulk : ∀ z ∈ interior core, P z)
    (edge : ∀ (E : Edge) (x : CollarProduct), x.1.1 = 0 → x.2 ∈ interior Pants.core → P (E.map x))
    (tip : ∀ (s : Sector) (z : CornerCoord), z.OnCore → P (sectorMap s z)) :
    ∀ z ∈ core, P z := by
  intro z hz
  rcases core_cases hz with h | ⟨e, x, h, rfl⟩ | ⟨e, x, h, rfl⟩ | ⟨s, y, h, rfl⟩
  · exact bulk z h
  · exact edge (.first e) x h.1 h.2
  · exact edge (.second e) x h.1 h.2
  · exact tip s y h

end

/-!
## The formulas on strata
-/

open ProductGeometry BlockPoint
open ToricCorner (thin)
open Klein (width)

/-- A scenario: compatible choices of data for our block geometry.
We have toric constructions uniformly for all sufficiently large R,
using overlap parameter δ possibly depending on R but converging to 0. -/
structure Parameters where
  collars : CollarSystem.MatchedCollars
  C : ℝ
  hC : 1 ≤ C
  S : ℝ
  hS : 100 ≤ S
  ε : ℝ
  δ : ℝ → ℝ
  shrink : Tendsto δ atTop (𝓝 0)
  f : ℝ → SectorFamily
  toric : ∀ᶠ R in atTop, ToricCorner.SectorConditions C S R ε (δ R) (f R)

namespace Parameters

variable (p : Parameters)

/-- Seam pitch. -/
def pitch (e : Seam) (R : ℝ) : ℝ :=
  if e.deep then 3 * thin R p.S else thin R 1

def panels : Edge → CollarSystem.Panels
  | .first e => p.collars.source e
  | .second e => p.collars.target e.source

/-- Edge formula (collar coordinates). -/
def face (E : Edge) : CalibrationFamily CollarProduct :=
  fun R _ => p.panels E (p.pitch E.cut R)

/-- Sector formula. -/
def piece (a : ToricCorner.Sector) : CalibrationFamily CornerCoord :=
  fun R => BlockGeometry.toric (p.f R) a

end Parameters

/-- Formula on block interiors. -/
def bulk : CalibrationFamily BlockPoint :=
  fun _ _ z => SurfaceCalibration.prod (pantsStatic z.coordinates.1) (pantsStatic z.coordinates.2)

namespace Parameters

variable (p : Parameters)

/-- The blockwise formulas. -/
def formula : Stratum → CalibrationFamily BlockPoint
  | .bulk => bulk
  | .edge E => along E.get (p.face E)
  | .tip s => along (sectorGet s) (p.piece s.toricLabel)

theorem pitch_pos (e : Seam) (R : ℝ) : 0 < p.pitch e R := by
  unfold pitch
  split
  · exact mul_pos (by norm_num) (ToricCorner.thin_pos ..)
  · exact ToricCorner.thin_pos ..

theorem pitch_small (e : Seam) : Tendsto (p.pitch e) atTop (𝓝 0) := by
  unfold pitch
  split
  · simpa only [mul_zero] using
      (ToricCorner.tendsto_thin (by linarith [p.hS] : 0 < p.S)).const_mul 3
  · exact ToricCorner.tendsto_thin zero_lt_one

/-- Base pitch of the sector's x ray matches. -/
theorem base_pitch (s : Sector) (R : ℝ) :
    s.ray.pace.base p.S R = p.pitch s.edge R := by
  unfold pitch
  split
  · next h => rw [s.ray_deep.mpr h]; rfl
  · next h => exact ToricCorner.PitchClass.base_eq_of_ne_deep (mt s.ray_deep.mp h) _ _

/-- Switch from formulas indexed by width to those indexed by R. -/
theorem change_pitch (e : Seam)
    {X : Type} [TopologicalSpace X] {x : X} {K : Set X}
    {P : ℝ × X → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x, P t) :
    ∀ᶠ t in near K x, P (p.pitch e t.1, t.2) :=
  around (((tendsto_nhdsWithin_iff.mpr
    ⟨p.pitch_small e, .of_forall (p.pitch_pos e)⟩).prodMap tendsto_id).eventually h)

theorem panels_ok (E : Edge) : CollarSystem.CollarConditions (p.panels E) p.collars.B := by
  cases E
  · exact p.collars.source_ok _
  · exact p.collars.target_ok _

/-- Swap the corner formula. -/
theorem piece_swap {a : ToricCorner.Sector} (ha : a.Valid) (z : CornerCoord) :
    Agrees quad z (p.piece a) (along Prod.swap (p.piece a.swap)) := by
  unfold Agrees
  filter_upwards [time p.toric, here] with t h ht
  exact toric_swap h ha ht

end Parameters

/-- Successful gluing. The fields characterize agreement with each of the
local formulas, in its own chart coordinates. -/
structure Assembled (p : Parameters) (w : CalibrationFamily BlockPoint) : Prop where
  inside {z : BlockPoint} : z ∈ interior core → Agrees core z w bulk
  seamCompatibility (E : Edge) {x : CollarProduct} : x.1.1 = 0 → x.2 ∈ interior Pants.core →
    Agrees half x (along E.map w) (p.face E)
  cornerCompatibility (s : Sector) {z : CornerCoord} : z.OnCore →
    Agrees quad z (along (sectorMap s) w) (p.piece s.toricLabel)

/-! ### Fixed rectangles -/
open CornerCoord (box)
open SignedCalibration (pullFamily)

/-- Uniform corner agreement on a rectangle. -/
def Covered (p : Parameters) (w : CalibrationFamily BlockPoint) (r R : ℝ) : Prop :=
  ∀ (s : Sector) (z : CornerCoord), z ∈ box r → z ∈ quad →
    Same z (pullFamily (sectorMap s) (w R)) (p.piece s.toricLabel R)

theorem Assembled.covered {p : Parameters} {w : CalibrationFamily BlockPoint} (hw : Assembled p w) :
    ∃ r : ℝ, 0 < r ∧ r ≤ width ∧ ∀ᶠ R in atTop, Covered p w r R := by
  obtain ⟨r, hr, h⟩ := CornerCoord.uniform_box_prod
    (P := fun R z => z ∈ quad → ∀ s,
      Same z (along (sectorMap s) w R) (p.piece s.toricLabel R))
    (fun z hz => (within_iff _).mp (eventually_all.mpr fun s => hw.cornerCompatibility s hz))
  exact ⟨min r width, lt_min hr width_pos, min_le_right .., h.mono fun _ h s z hz hq =>
    h z (CornerCoord.box_mono (min_le_left ..) hz) hq s⟩

end Yamabe.Surgery.BlockGeometry

end

end OAI
