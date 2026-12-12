module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.System
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.EndpointControl
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic

/-!
# Reading the GHZ system off a ridge

In a model over any season, the GHZ points of a ridge as balanced cells.
Triangle interpolation-upgrade of endpoint controls; crossing formula;
translation-invariant call estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Circuit ShiftedLattice Figure
open scoped unitInterval Matrix

variable [Sound] [Frames] [HasCellAction] {ι : Type} {s : Season ι}
variable {m : Model s} (r : Ridge m) {X Y : ThermalReg s.thermalScale}

def xyz (hX : X.Warm) (i : ι) : Config (X i) :=
  (hX.dyadic.nonempty_config i).some

open Classical in
/-- GHZ cells with an arbitrary choice of bit coordinates; default
at non-warm registers. -/
def shape (r : Ridge m) (X : ThermalReg s.thermalScale) (a b : ℝ) : Cell m.W (m.post X) :=
  if hX : X.Warm then (r.signed_core hX (xyz hX) a b).choose else cellO _ _

lemma balanced (X : ThermalReg s.thermalScale) (a b : ℝ) : Balanced (cellO _ _) (shape r X a b) := by
  unfold shape
  split
  · rename_i hX
    exact (r.signed_core hX (xyz hX) a b).choose_spec.2
  · exact .refl _

lemma pt_shape (hX : X.Warm) (a b : ℝ) :
    (signed hX (xyz hX) a b).pt m = (shape r X a b).point := by
  rw [shape, dite_eq_left hX]
  exact (r.signed_core hX (xyz hX) a b).choose_spec.1

lemma dist_shape_sq (hX : X.Warm) (a b a' b' : ℝ) :
    dist (shape r X a b) (shape r X a' b') ^ 2 =
      X.rate / 2 * ((a - a') ^ 2 + (b - b') ^ 2) := by
  rw [← Cell.dist_point, ← pt_shape r hX, ← pt_shape r hX, r.dist_signed_sq]

lemma chord_shape (hX : X.Warm) (a b a' b' : ℝ) (p : I) :
    CAT.chord (shape r X a b) (shape r X a' b') p =
      shape r X (ray a a' p) (ray b b' p) := by
  apply Cell.point_injective
  simp only [Cell.point_chord, ← pt_shape r hX, r.chord_signed]

variable [Basic m]

lemma pt_shape_le (hX : X.Warm) (c : ∀ i, Config (X i)) {a b : ℝ} (h : a ≤ b) :
    (signed hX c a b).pt m = (shape r X a b).point :=
  (Basic.pt_signed_le hX _ _ h).trans (pt_shape ..)

lemma pt_shape_wire (hX : X.Warm) (a : ℝ) :
    (Figure.wire hX a).pt m = (shape r X a a).point :=
  (Basic.pt_signed_diag hX _ _).symm.trans (pt_shape ..)

lemma shape_zero (X : ThermalReg s.thermalScale) : shape r X 0 0 = cellO _ _ := by
  by_cases hX : X.Warm
  · exact Cell.point_injective ((pt_shape_wire r hX _).symm.trans (Basic.pt_wire_zero hX))
  · rw [shape, dite_eq_right hX]

lemma pack_shape (hX : X.Warm) (hY : Y.Warm) {a b : ℝ} (h : a ≤ b) :
    shape r X a b ⊠ shape r Y a b = shape r (X ◇ Y) a b := by
  apply Cell.point_injective
  rw [← Basic.pt_cell_prod (pt_shape r hX a b) (pt_shape r hY a b),
    Basic.pt_prod_signed]
  exact pt_shape_le r (hX.pair hY) _ h

abbrev perm (m : Model s) (e : ∀ i, X i ≃ Y i) : m.post X ⇝ m.post Y :=
  MatrixIso.perm (fun j => e (m.ix j))

lemma run_shape (e : ∀ i, X i ≃ Y i) (hX : X.Warm) {a b : ℝ} (h : a ≤ b) :
    run (perm m e) (shape r X a b) = shape r Y a b := by
  apply Cell.point_injective
  exact (Basic.pt_cell_relabel (pt_shape r hX a b) e).symm.trans
    ((Basic.pt_relabel_signed hX (hX.equiv e) _ _ e h).trans (pt_shape ..))

omit [Basic m] in
private lemma call_base (hX : X.Warm) (a b u v z : ℝ) :
    call (shape r X a b) (shape r X u v) z ≤
      call (shape r X 0 0) (shape r X (u-a) (v-b)) z := by
  let p : I := ⟨1/2, by constructor <;> norm_num⟩
  have h := call_chord_le (shape r X (2*a) (2*b)) (shape r X 0 0)
    (shape r X (2*a) (2*b)) (shape r X (2*(u-a)) (2*(v-b))) 0 (2*z) p
  rw [← call_to_chord] at h
  simp only [chord_shape r hX, ray, p, mul_zero, call_zero, gap_self, zero_add] at h
  ring_nf at h ⊢
  exact h

lemma shape_decay (hX : X.Warm) (a b u v : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    call (shape r X a b) (shape r X u v) z ≤
      let d := dist (shape r X a b) (shape r X u v)
      2 * d * Real.exp (-z / d) := by
  apply (call_base r hX ..).trans
  rw [← Cell.call_point, shape_zero, point_cellO, ← pt_shape r hX, dist_comm,
    ← Real.sqrt_sq dist_nonneg, dist_shape_sq r hX]
  exact Basic.call_signed_decay hX _ _ _ hz

omit [Sound] [Frames] [HasCellAction] in
private lemma ray_self (x : ℝ) (p : I) : ray x x p = x := by unfold ray; ring

lemma shear_chord (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b : ℝ} (h : a ≤ b) (p : I) (hp : (p:ℝ) ≤ 1/2) :
    CAT.chord (shape r X a a ⊠ shape r X b b)
      (run (shear (m.post X) (fun j => c (m.ix j))) (shape r X a a ⊠ shape r X b b)) p =
    shape r X a (a + p * (b-a)) ⊠
      run (GHZ.wing (m.post X) (fun j => c (m.ix j))) (shape r X (b - p * (b-a)) b) := by
  have w : (west hX c a b a b).pt m = (shape r X a a ⊠ shape r X b b).point :=
    Basic.pt_cell_prod (pt_shape_le _ _ _ le_rfl) (pt_shape_le _ _ _ le_rfl)
  have start : (chart hX c a b a b).pt m = (shape r X a a ⊠ shape r X b b).point := by
    rw [chart, ite_eq_left h]
    exact w
  have finish : (chart hX c a b b a).pt m = (east hX c a b b a).pt m := by
    unfold chart
    split
    · rename_i h'
      obtain rfl := h.antisymm h'
      exact r.tie _ _ h _
    · rfl
  have rel := Basic.pt_cell_relabel (Y := X ◇ X) w (fun i => (c i).shear)
  have finish' : (chart hX c a b b a).pt m =
      (run (shear (m.post X) (fun j => c (m.ix j))) (shape r X a a ⊠ shape r X b b)).point :=
    finish.trans rel
  apply Cell.point_injective
  rw [Cell.point_chord, ← start, ← finish', r.chord_chart _ _ h h]
  have hu : 0 ≤ p * (b-a) := mul_nonneg p.prop.1 (sub_nonneg.mpr h)
  have hv : a + p * (b-a) ≤ b - p * (b-a) := by
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]
  rw [ray_self, ray_self,
    show ray a b p = a + p * (b-a) by unfold ray; ring,
    show ray b a p = b - p * (b-a) by unfold ray; ring,
    chart, ite_eq_left hv]
  apply Basic.pt_cell_prod (pt_shape_le _ _ _ (le_add_of_nonneg_right hu))
  rw [← Basic.pt_wing_signed]
  exact Basic.pt_cell_wing (pt_shape_le _ _ _ (sub_le_self _ hu)) _

omit [Sound] [Frames] [HasCellAction] in
private lemma exists_ray {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    ∃ p, ray a c p = b := by
  have : b ∈ Set.Icc a c := ⟨h, k⟩
  rw [← segment_eq_Icc (h.trans k), segment_eq_image] at this
  obtain ⟨p, hp, e⟩ := this
  exact ⟨⟨p, hp⟩, e⟩

variable {g : (m.post X ◇ m.post Y) ⇝ (m.post X ◇ m.post Y)}

omit [Basic m] in
private lemma interpolate (x : Cell m.W (m.post X)) (hY : Y.Warm)
    {a b a' b' : ℝ} (p : I)
    (h : run g (x ⊠ shape r Y a b) = x ⊠ shape r Y a b)
    (h' : run g (x ⊠ shape r Y a' b') = x ⊠ shape r Y a' b') :
    run g (x ⊠ shape r Y (ray a a' p) (ray b b' p)) =
      x ⊠ shape r Y (ray a a' p) (ray b b' p) := by
  rw [← chord_shape r hY, pack_chord_left, (isometry_run g).map_chord, h, h']

lemma unit_ctrl (ok : m.OK) (hX : X.Warm) (hY : Y.Warm)
    {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (hu : ∀ j, (g.mat j)ᴴ * g.mat j = 1)
    (hz : ∀ j (p q : X (m.ix j) × Y (m.ix j)), p.1 ≠ q.1 → g.mat j p q = 0) :
    run g (shape r X a c ⊠ shape r Y b b) = shape r X a c ⊠ shape r Y b b := by
  have edge {u} (h : u = a ∨ u = c) :
      run g (shape r X a c ⊠ shape r Y u u) = shape r X a c ⊠ shape r Y u u := by
    apply Cell.ext
    rw [Cell.run_val, Cell.val, ← Basic.pt_cell_prod (pt_shape r hX a c) (pt_shape_wire r hY u),
      Figure.val_pt _ _ ok]
    exact fixed_endpoint (Y := Y) (m := m) (g := g) hu hz (xyz hX) (ha.trans hb) h
  obtain ⟨p, rfl⟩ := exists_ray ha hb
  exact interpolate r _ hY p (edge (.inl rfl)) (edge (.inr rfl))

omit [Sound] [Frames] [HasCellAction] [Basic m] in
lemma perm_unitary (m : Model s) (e : ∀ i, X i ≃ X i) (j) :
    ((perm m e).mat j)ᴴ * (perm m e).mat j = 1 := by
  simp

omit [Sound] [Frames] [HasCellAction] [Basic m] in
lemma perm_control (m : Model s) (e : ∀ i, X i × Y i ≃ X i × Y i)
    (he : ∀ i p, (e i p).1 = p.1) (j) (p q : X (m.ix j) × Y (m.ix j)) (ne : p.1 ≠ q.1) :
    (perm m (X := X ◇ Y) (Y := X ◇ Y) e).mat j p q = 0 := by
  rw [perm, MatrixIso.mat_perm, Equiv.pmat_apply', ite_eq_right]
  rintro rfl
  exact ne (he _ _)

lemma ghz_ctrl (ok : m.OK)
    (e : ∀ i, X i × Y i ≃ X i × Y i)
    (he : ∀ i p, (e i p).1 = p.1) (hX : X.Warm) (hY : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (perm m (X := X ◇ Y) (Y := X ◇ Y) e) (shape r X a d ⊠ shape r Y b c) =
      shape r X a d ⊠ shape r Y b c := by
  let g : (m.post X ◇ m.post Y) ⇝ (m.post X ◇ m.post Y) := perm m (X := X ◇ Y) (Y := X ◇ Y) e
  let P x y := run g (shape r X a d ⊠ shape r Y x y) = shape r X a d ⊠ shape r Y x y
  have ac := ha.trans hb
  have ad := ac.trans hc
  have diag {x} (hx : a ≤ x) (hd : x ≤ d) : P x x :=
    unit_ctrl r ok hX hY hx hd (perm_unitary m (X := X ◇ Y) e) (perm_control m e he)
  have corner : P a d := by
    unfold P
    rw [pack_shape r hX hY ad]
    exact run_shape (Y := X ◇ Y) r e (hX.pair hY) ad
  have edge : P a c := by
    obtain ⟨p, rfl⟩ := exists_ray ac hc
    simpa only [ray_self] using interpolate r _ hY p (diag le_rfl ad) corner
  obtain ⟨p, rfl⟩ := exists_ray ha hb
  simpa only [ray_self] using interpolate r _ hY p edge (diag ac hc)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width
