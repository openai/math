module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spire
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PanelGap
import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan

/-!
# Horizontal inputs to the two-slot peak binder

Low request fields, controlling cost and uniformity at *one literal* pair
station. Used in the variant on the P4 and P5 vertical comparison.

* `Site` is the literal binary station geometry.
* `Site.Clear g`: the rate `g` suffices per unit aperture, at just the two
  hub indices. Used even for calls with zero width in some other colors.
* `Layout` additionally fixes two slot width units (rational vectors)
  and a geometric overhead multiple `C`. Certain processor applications
  need strict inequalities in **all** colors over this overhead.
* `Layout.Full μ` includes calibration for the monic relation
  (setting up the stronger "Ceremony" outputs).

All are independent of epochs, fee calendars, apertures and masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Geometry of one binary station request. One spire (including slot
numbers `x`, `y`), one stationary terrain, slot faces `X` and `Y`, hub indices
`i` and `j`. -/
structure Site (l : S.Scope p) (y : ℕ → S.QuakeShape) where
  s : Spire l
  t : Terrain l y
  X : Face
  Y : Face
  i : X
  j : Y

namespace Site

variable (P : Site l y)

/-- Total face. -/
abbrev F : Face := P.X ∪ P.Y

def side (d : Bool) : Face := if d then P.Y else P.X

abbrev hub : S.clock.Color := P.t.colors P.i
abbrev fuel : ℝ := S.clock.fuel P.hub P.s.w

structure Good : Prop where
  panels : Nonempty S.clock.Panel
  dim (k : S.clock.Panel) : 0 < S.clock.dim k
  sane : P.s.Sane
  left : P.X.slots = {P.s.x}
  right : P.Y.slots = {P.s.y}
  stays : P.s.Stays P.t.venue
  fits : P.t.Fits P.F
  hub : P.t.colors P.j = P.hub
  spans : S.clock.Spans p (P.s.q.shape.order false) P.hub P.s.w

abbrev polar (G : Face) : (G → ℝ) →ₗ[ℝ] (S.clock.Jump → ℝ) :=
  S.clock.polar fun i => P.t.colors i

def span (G : Face) : (G → ℝ) →ₗ[ℝ] (S.clock.Panel → ℝ) :=
  S.clock.span.comp (P.polar G)

/-- Low-import version of `Spire.gap`. -/
def gap (v : S.clock.Jump → ℝ) (k : S.clock.Panel) : ℝ :=
  Wall.panelGap p (S.clock.span v ∘ (P.s.q.arr false).panelEquiv)
    ((P.s.q.arr false).panelEquiv.symm k)

/-- Sufficient rates at each of the two hub indices. Their *combined*
horizontal load clears the overhead (using equality of the hub colors). -/
structure Clear (g : ℝ) : Prop where
  pos : 0 < g
  stock : 1 < g * P.fuel
  room (k) : 1 < g * P.s.w k * P.gap (S.clock.len P.hub) k

end Site

/-- Width units and peak overhead multiple. -/
structure Layout (P : Site l y) where
  hx : P.X → ℚ
  hy : P.Y → ℚ
  C : ℚ

namespace Layout

variable {P : Site l y} (L : Layout P)

abbrev wx (i : P.X) : ℝ := L.hx i
abbrev wy (j : P.Y) : ℝ := L.hy j

abbrev total : S.clock.Jump → ℝ := P.polar P.X L.wx + P.polar P.Y L.wy

structure Positive : Prop where
  pos_x (i) : 0 < L.hx i
  pos_y (j) : 0 < L.hy j
  pos : 0 < L.C

structure Good : Prop extends L.Positive where
  left : 1 < P.fuel * (L.C * L.wx P.i)
  right : 1 < P.fuel * (L.C * L.wy P.j)
  room (k) : 2 < L.C * P.s.w k * P.gap L.total k

/-- Weak layout for calls with nonnegative widths. -/
structure Weak : Prop where
  nn_x : 0 ≤ L.hx
  nn_y : 0 ≤ L.hy
  pos : 0 < L.C
  left : 1 < P.fuel * (L.C * L.wx P.i)
  right : 1 < P.fuel * (L.C * L.wy P.j)
  room (k) : 2 < L.C * P.s.w k * P.gap L.total k

/-- Additional calibration for "Full" (alongside `Good`). -/
structure Full (μ : ℝ) : Prop where
  μ_pos : 0 < μ
  aligned : P.span P.X L.wx = P.span P.Y L.wy
  panel (k) :
    ∃ u, P.span P.X u = Pi.single k 1 ∧ ∀ i, |u i| ≤ P.s.w k * (μ * L.wx i)

end Layout

namespace Site

variable (P : Site l y)

lemma left : P.X ⊆ P.F := Finset.subset_union_left
lemma right : P.Y ⊆ P.F := Finset.subset_union_right

abbrev i' : P.F := ⟨P.i, P.left P.i.property⟩
abbrev j' : P.F := ⟨P.j, P.right P.j.property⟩

private lemma panelGap_add {n : ℕ} {α : Type*} (p : ℕ)
    (a b : Fin n ⊕ α → ℝ) (k) :
    Wall.panelGap p (a + b) k = Wall.panelGap p a k + Wall.panelGap p b k := by
  cases k with
  | inl =>
    simp only [Wall.panelGap, Wall.legGap, Function.comp_apply, Pi.add_apply]
    split <;> ring
  | inr => rfl

lemma gap_add (v w) (k) : P.gap (v + w) k = P.gap v k + P.gap w k := by
  unfold gap
  rw [map_add]
  exact panelGap_add p _ _ _

lemma gap_smul (r : ℝ) (v k) : P.gap (r • v) k = r * P.gap v k := by
  unfold gap
  rw [map_smul]
  exact Wall.panelGap_smul (p:=p) _ r _

def gapForm (k : S.clock.Panel) : (S.clock.Jump → ℝ) →ₗ[ℝ] ℝ where
  toFun v := P.gap v k
  map_add' v w := P.gap_add v w k
  map_smul' r v := P.gap_smul r v k

lemma gapForm_apply (k v) : P.gapForm k v = P.gap v k := rfl

lemma polar_sum (G : Face) (x : G → ℝ) :
    P.polar G x = ∑ c, x c • S.clock.len (P.t.colors c) := by
  funext k
  rw [Finset.sum_apply]
  rfl

lemma gap_polar (G : Face) (x : G → ℝ) (k) :
    P.gap (P.polar G x) k =
      ∑ c, x c * P.gap (S.clock.len (P.t.colors c)) k := by
  rw [← gapForm_apply, polar_sum, map_sum]
  simp only [gapForm_apply, gap_smul]

namespace Good

variable {P} (h : P.Good)
include h

lemma slots : P.F.slots = P.s.slots := by
  have e : P.F.slots = P.X.slots ∪ P.Y.slots := Finset.image_union _ _
  rw [e, h.left, h.right]
  exact Finset.singleton_union _ _

lemma slot_x {c} (hc : c ∈ P.X) : c.1 = P.s.x :=
  Finset.mem_singleton.mp (h.left ▸ (Finset.mem_image_of_mem _ hc : c.1 ∈ P.X.slots))

lemma slot_y {c} (hc : c ∈ P.Y) : c.1 = P.s.y :=
  Finset.mem_singleton.mp (h.right ▸ (Finset.mem_image_of_mem _ hc : c.1 ∈ P.Y.slots))

lemma disjoint : Disjoint P.X P.Y :=
  Finset.disjoint_left.mpr fun _ hx hy => h.sane.diff ((h.slot_x hx).symm.trans (h.slot_y hy))

lemma corners : P.i' ≠ P.j' :=
  fun e => Finset.disjoint_left.mp h.disjoint P.i.property
    (show (P.i':Col) ∈ P.Y by rw [e]; exact P.j.property)

lemma quake {z} (hz : z ∈ P.s.slots) : P.t.venue.quake z = P.s.q := by
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact h.stays.x
  rw [Finset.mem_singleton.mp hz, h.stays.y]

lemma legal : P.s.q.Legal :=
  h.stays.x ▸ h.fits.legal.legal _ (h.slots.symm ▸ P.s.x_mem)

lemma standard : P.s.q.Standard :=
  h.stays.x ▸ h.fits.legal.standard _ (h.slots.symm ▸ P.s.x_mem)

lemma spread {c} (hc : c ∈ P.F) : S.clock.Spread (Real.log p) (P.t.colors c) :=
  (h.fits.legal.chamber c hc).2

lemma strict {c} (hc : c ∈ P.F) (side : Bool) :
    S.clock.Strict (P.s.q.shape.order side) (P.t.colors c) := by
  have s : c.1 ∈ P.F.slots := Finset.mem_image_of_mem _ hc
  rw [h.slots] at s
  have e : y c.1 = P.s.q.shape := congrArg FieldSetup.Scope.Quake.shape (h.quake s)
  have h' := (h.fits.legal.chamber c hc).1
  have u (b) : P.s.q.shape.order b = P.s.q.shape.order true := by
    cases b
    · exact h.sane.ordinary
    · rfl
  rwa [u, ← u (P.t.side c), ← e]

lemma gap_pos {c} (hc : c ∈ P.F) (k) :
    0 < P.gap (S.clock.len (P.t.colors c)) k :=
  ((P.s.q.arr false).inBand_wallWidth p.prop.pos (h.strict hc false)
    (h.spread hc)).panelGap_pos _

lemma fuel_pos : 0 < P.fuel :=
  S.clock.fuel_pos h.sane.native.pos
    (h.strict P.i'.property false).basic.onset_slack_pos

lemma gap_le {G : Face} (hg : G ⊆ P.F) {x : G → ℝ} (hx : 0 ≤ x) (a : G) (k) :
    x a * P.gap (S.clock.len (P.t.colors a)) k ≤ P.gap (P.polar G x) k := by
  rw [P.gap_polar]
  exact Finset.single_le_sum
    (f := fun b => x b * P.gap (S.clock.len (P.t.colors b)) k)
    (fun b _ => mul_nonneg (hx b) (h.gap_pos (hg b.property) k).le)
    (Finset.mem_univ _)

end Good

lemma Clear.mono {P : Site l y} {g g'} (h : P.Clear g) (hle : g ≤ g') : P.Clear g' := by
  have mono {x : ℝ} (hx : 1 < g * x) : 1 < g' * x :=
    hx.trans_le (mul_le_mul_of_nonneg_right hle
      (pos_of_mul_pos_right (zero_lt_one.trans hx) h.pos.le).le)
  exact ⟨h.pos.trans_le hle, mono h.stock, fun k => by
    rw [mul_assoc]; exact mono (by rw [← mul_assoc]; exact h.room k)⟩

end Site

namespace Layout

variable {P : Site l y} {L : Layout P}

/-- Build a weak layout with overhead clearing the hub indices. -/
lemma coverWeak (h : P.Good) {g} (hg : P.Clear g) (ux' : 0 ≤ L.hx) (uy' : 0 ≤ L.hy)
    (hpos : 0 < L.C)
    (hx : g ≤ L.C * L.wx P.i) (hy : g ≤ L.C * L.wy P.j) : L.Weak := by
  have gx := hg.mono hx
  have gy := hg.mono hy
  refine ⟨ux', uy', hpos, (by rw [mul_comm]; exact gx.stock),
    (by rw [mul_comm]; exact gy.stock), ?_⟩
  intro k
  have ux : 0 ≤ L.wx := fun i => (Rat.cast_nonneg.mpr (ux' i))
  have uy : 0 ≤ L.wy := fun j => (Rat.cast_nonneg.mpr (uy' j))
  have v : 0 ≤ (L.C:ℝ) * P.s.w k :=
    mul_nonneg (Rat.cast_nonneg.mpr hpos.le) (h.sane.native.pos k).le
  calc
    (2:ℝ)
        = 1 + 1 := one_add_one_eq_two.symm
    _ < L.C * P.s.w k * (L.wx P.i * P.gap (S.clock.len (P.t.colors P.i)) k)
        + L.C * P.s.w k * (L.wy P.j * P.gap (S.clock.len (P.t.colors P.j)) k) := by
          apply add_lt_add
          · rw [← mul_assoc, mul_right_comm (L.C:ℝ)]
            exact gx.room k
          · rw [h.hub, ← mul_assoc, mul_right_comm (L.C:ℝ)]
            exact gy.room k
    _ ≤ _ := by
      rw [← mul_add, total, P.gap_add]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (h.gap_le P.left ux P.i k) (h.gap_le P.right uy P.j k)) v



lemma Good.weak (h : L.Good) : L.Weak :=
  ⟨fun i => (h.pos_x i).le, fun j => (h.pos_y j).le, h.pos, h.left, h.right, h.room⟩

/-- Build a layout with overhead clearing the hub indices. -/
lemma cover (h : P.Good) {g} (hg : P.Clear g) (hpos : L.Positive)
    (hx : g ≤ L.C * L.wx P.i) (hy : g ≤ L.C * L.wy P.j) : L.Good := by
  have r := coverWeak h hg (fun i => (hpos.pos_x i).le) (fun j => (hpos.pos_y j).le)
    hpos.pos hx hy
  exact ⟨hpos,r.left,r.right,r.room⟩

lemma Weak.left_pos (s : L.Weak) (h : P.Good) : 0 < L.wx P.i :=
  pos_of_mul_pos_right (pos_of_mul_pos_right (zero_lt_one.trans s.left) h.fuel_pos.le)
    (Rat.cast_nonneg.mpr s.pos.le)

lemma Weak.right_pos (s : L.Weak) (h : P.Good) : 0 < L.wy P.j :=
  pos_of_mul_pos_right (pos_of_mul_pos_right (zero_lt_one.trans s.right) h.fuel_pos.le)
    (Rat.cast_nonneg.mpr s.pos.le)

end Layout

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
