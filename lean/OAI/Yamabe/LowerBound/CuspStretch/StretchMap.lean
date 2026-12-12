module

public import OAI.Yamabe.LowerBound.CuspStretch.RadialProfile
public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Surgery.Pants.SurfaceModel
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
import OAI.Yamabe.Surgery.Pants.Collar
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.LocalInverse

/-!
The radial stretch defines an injective local diffeomorphism into the interior of the pants.
-/

namespace OAI

noncomputable section

open Yamabe.Manifolds Yamabe.Surgery Yamabe.Surgery.Pants Yamabe.Surgery.Klein Filter Topology

namespace Yamabe.LowerBound.CuspStretch

local notation "Cyl" => ℝ × AddCircle (1 : ℝ)

def StretchRelation (δ : ℝ) (N : ℕ) (x y : Pants) : Prop :=
  ∃ (i : Fin 3) (z : Cyl), |z.1| < width ∧ cuff i z = x ∧ y = cuff i (stretchedRadius δ N z.1, z.2)

/-- Apply the profile on all three cuffs. -/
public def stretch (δ : ℝ) (N : ℕ) (x : Pants) : Pants :=
  if boundary x < width then Classical.epsilon (StretchRelation δ N x) else x

variable {δ : ℝ} {x : Pants}

lemma cover (hx : boundary x < width) :
    ∃ (i : Fin 3) (z : Cyl), |z.1| < width ∧ cuff i z = x := by
  obtain ⟨i, hi⟩ := boundary_exists_band x hx
  exact ⟨i, inverseCollar i x, inverseCollar_width i x hi, cuff_inverseCollar i x hi⟩

lemma stretch_cuff (N : ℕ) (i : Fin 3) {z : Cyl} (hz : |z.1| < width) :
    stretch δ N (cuff i z) = cuff i (stretchedRadius δ N z.1, z.2) := by
  have hw : boundary (cuff i z) < width := by rw [boundary_cuff i hz]; exact (abs_lt.mp hz).2
  have h : StretchRelation δ N (cuff i z) (stretch δ N (cuff i z)) := by
    rw [stretch, ite_eq_left hw]
    exact Classical.epsilon_spec ⟨_, i, z, hz, rfl, rfl⟩
  obtain ⟨j, y, hy, e, he⟩ := h
  obtain ⟨rfl, rfl⟩ := (cuff_injective j i hy hz).mp e
  exact he

public lemma stretch_cuffL (N : ℕ) (i : Fin 3) {z : ℝ × ℝ} (hz : |z.1| < width) :
    stretch δ N (cuffL i z) = cuffL i (stretchedRadius δ N z.1, z.2) :=
  stretch_cuff N i (z := (z.1, z.2)) hz

variable (hδ : 0 < δ) (hw : 3 * δ < width) (N : ℕ)
include hδ

public lemma stretch_bulk (hx : 3 * δ ≤ boundary x) : stretch δ N x = x := by
  by_cases h : boundary x < width
  · obtain ⟨i, z, hz, rfl⟩ := cover h
    rw [boundary_cuff i hz] at hx
    rw [stretch_cuff N i hz, stretchedRadius_bulk hδ N hx]
  · rw [stretch, ite_eq_right h]

public lemma localDiffeomorphismAt_stretchedRadius (p : ℝ) : LocalDiffeomorphismAt ⊤
    (stretchedRadius δ N) p := by
  have h : SmoothAt ⊤ (stretchedRadius δ N) p := SmoothAt.of_contDiff stretchedRadius_contDiff
  apply h.localDiffeomorphismAt_of_bijective_fderiv le_top
  have hne := (deriv_stretchedRadius_pos (p := p) hδ N).ne'
  constructor
  · intro u v huv
    rw [fderiv_eq_deriv_mul, fderiv_eq_deriv_mul] at huv
    exact mul_left_cancel₀ hne huv
  · intro u
    exact ⟨u / deriv (stretchedRadius δ N) p, by rw [fderiv_eq_deriv_mul]; field_simp⟩

public lemma stretchedRadius_lt {p r : ℝ} (hr : 3 * δ ≤ r) (hp : p < r) : stretchedRadius δ N p < r :=
  (stretchedRadius_strictMono hδ N hp).trans_eq (stretchedRadius_bulk hδ N hr)

include hw

public lemma stretchedRadius_width {p : ℝ} (hp : |p| < width) : |stretchedRadius δ N p| < width := by
  rw [abs_of_pos (stretchedRadius_pos hδ N)]
  exact stretchedRadius_lt hδ N hw.le (abs_lt.mp hp).2

public lemma bdry_stretch (x : Pants) :
    boundary (stretch δ N x) = stretchedRadius δ N (boundary x) := by
  rcases lt_or_ge (boundary x) width with hx | hx
  · obtain ⟨i, z, hz, rfl⟩ := cover hx
    rw [boundary_cuff i hz, stretch_cuff N i hz]
    exact boundary_cuff i (stretchedRadius_width hδ hw N hz)
  · rw [stretch_bulk hδ N (hw.le.trans hx), stretchedRadius_bulk hδ N (hw.le.trans hx)]

public lemma injective : Function.Injective (stretch δ N) := by
  intro x y he
  have hb : boundary x = boundary y := by
    apply (stretchedRadius_strictMono hδ N).injective
    rw [← bdry_stretch hδ hw, ← bdry_stretch hδ hw, he]
  rcases lt_or_ge (boundary x) width with h | h
  · obtain ⟨i, z, hz, rfl⟩ := cover h
    obtain ⟨j, u, hu, rfl⟩ := cover (hb ▸ h)
    rw [stretch_cuff N i hz, stretch_cuff N j hu] at he
    obtain ⟨rfl, hzu⟩ := (cuff_injective i j (stretchedRadius_width hδ hw N hz)
      (stretchedRadius_width hδ hw N hu)).mp he
    rw [boundary_cuff i hz, boundary_cuff i hu] at hb
    exact congrArg (cuff i) (Prod.ext hb (Prod.mk.inj hzu).2)
  · rwa [stretch_bulk hδ N (hw.le.trans h), stretch_bulk hδ N (hw.le.trans (hb ▸ h))] at he

public lemma localDiffeomorphismAt_stretch (x : Pants) : LocalDiffeomorphismAt ⊤ (stretch δ N) x := by
  rcases lt_or_ge (boundary x) width with hx | hx
  · obtain ⟨i, z, hz, rfl⟩ := cover hx
    -- Work in cuff coordinates on both sides.
    apply (cuff_invLocalDiffeomorphismAt i hz).localDiffeomorphismAt.comp_right_iff.mp
    have hl : LocalDiffeomorphismAt ⊤ (Prod.map (stretchedRadius δ N) id) z := (localDiffeomorphismAt_stretchedRadius hδ N z.1).prodMap LocalDiffeomorphismAt.id
    have hr : LocalDiffeomorphismAt ⊤ (cuff i) (Prod.map (stretchedRadius δ N) id z) :=
      (cuff_invLocalDiffeomorphismAt i (stretchedRadius_width hδ hw N hz)).localDiffeomorphismAt
    refine (hr.comp hl).congr ?_
    filter_upwards [continuousAt_fst.abs.eventually (eventually_lt_nhds hz)] with y hy
    exact stretch_cuff N i hy
  · refine LocalDiffeomorphismAt.id.congr ?_
    filter_upwards [continuous_boundary.continuousAt.eventually
      (lt_mem_nhds (hw.trans_le hx))] with y hy
    exact stretch_bulk hδ N hy.le

end Yamabe.LowerBound.CuspStretch

end

end OAI
