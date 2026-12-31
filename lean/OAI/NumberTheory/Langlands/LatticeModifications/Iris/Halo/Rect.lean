module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Reach
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap

/-! # Rectangles of patches -/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}
variable (X Y : Cord d)

theorem weighs {x y} (hx : X.Weighs x) (hy : Y.Weighs y) :
    (X*Y).Weighs (x*y) where
  pos := (hx.pos.and hy.pos).mono fun _ h => mul_pos h.1 h.2
  gross := (hx.gross.mul hy.gross).congr (by
    intro i
    rw [div_mul_div_comm, ←(d.g i).isRank.tensor]
    rfl)

variable [Rich X] [Rich Y]

instance : Rich (X*Y) :=
  rich_of _ (clear X) (weighs X Y (Rich.has.choose_spec) (Rich.has.choose_spec))

omit [Rich X] in
theorem spread (p) (h : price X p = 0) :
    price (X*Y) (fun i => p i * (d.g i).rank (Y.wire i)) = 0 := by
  obtain ⟨r,hr⟩ := Rich.has (X := Y)
  refine Eq.trans ?_ (Bud.negligible_mul h ((Bud.lot_eq_bill _).mpr hr.gross))
  apply Bud.lot_congr
  exact .of_forall (by intro i; dsimp only; rw [div_mul_div_comm, mul_assoc]; rfl)


omit [Rich X] [Rich Y] in
theorem swap_price (p) : price (X*Y) p = price (Y*X) p := by
  apply Bud.lot_congr
  exact .of_forall (by
    intro i
    change _ / (_ * (_ * _)) = _
    rw [mul_comm (X.unit i)]
    rfl)

theorem below_rect {A A' B B'} (h : X.Below A A') (k : Y.Below B B') :
    (X*Y).Below (X.rect Y A B) (X.rect Y A' B') := by
  apply (nonneg _ ..).antisymm'
  rw [←zero_add (0 : Bud d.U)]
  nth_rw 1 [←spread X Y _ h]
  rw [←spread Y X _ k, swap_price Y X, price_add]
  exact pricey _ (.of_forall fun i => (d.g i).gap_rect ..)

variable {X Y}

def box : Patch X → Patch Y → Patch (X*Y) :=
  Quotient.lift₂ (fun A B => post _ (X.rect Y A B)) fun _ _ _ _ h k =>
    (post_eq _).mpr ⟨below_rect X Y h.1 k.1, below_rect X Y h.2 k.2⟩

@[simp] theorem post_box (A B) : post _ (X.rect Y A B) = box (post X A) (post Y B) := rfl

@[gcongr] theorem box_le {a a' : Patch X} {b b' : Patch Y} (h : a ≤ a') (k : b ≤ b') :
    box a b ≤ box a' b' := by
  obtain ⟨A,rfl⟩ := present X a
  obtain ⟨A',rfl⟩ := present X a'
  obtain ⟨B,rfl⟩ := present Y b
  obtain ⟨B',rfl⟩ := present Y b'
  exact below_rect X Y h k


@[simp] theorem box_top : box (X := X) (Y := Y) ⊤ ⊤ = ⊤ :=
  post_same _ (.of_forall fun i => (d.g i).rect_top_top)

section
variable (a a' : Patch X) (b b' : Patch Y) (t : ℝ)

theorem sup_box : box (a ⊔ a') b = box a b ⊔ box a' b := by
  obtain ⟨A,rfl⟩ := present _ a
  obtain ⟨A',rfl⟩ := present _ a'
  obtain ⟨B,rfl⟩ := present _ b
  exact post_same _ (.of_forall fun i => (d.g i).sup_rect ..)

theorem box_sup : box a (b ⊔ b') = box a b ⊔ box a b' := by
  obtain ⟨A,rfl⟩ := present _ a
  obtain ⟨B,rfl⟩ := present _ b
  obtain ⟨B',rfl⟩ := present _ b'
  exact post_same _ (.of_forall fun i => (d.g i).rect_sup ..)

theorem lag_box : box (lag t a) b = lag t (box a b) := by
  obtain ⟨A,rfl⟩ := present _ a
  obtain ⟨B,rfl⟩ := present _ b
  exact post_same _ (.of_forall fun i => (d.g i).shift_rect ..)

theorem box_lag : box a (lag t b) = lag t (box a b) := by
  obtain ⟨A,rfl⟩ := present _ a
  obtain ⟨B,rfl⟩ := present _ b
  exact post_same _ (.of_forall fun i => (d.g i).rect_shift ..)

end

variable (Y)

def wall (a : Patch X) : Patch (X*Y) := box a ⊤

@[simp] theorem wall_top : wall (X := X) Y ⊤ = ⊤ := box_top

theorem wall_lag (a : Patch X) (t) : wall Y (lag t a) = lag t (wall Y a) := lag_box ..

theorem wall_sup (a b : Patch X) : wall Y (a ⊔ b) = wall Y a ⊔ wall Y b := sup_box ..


theorem wall_inf (a b : Patch X) : wall Y (a ⊓ b) = wall Y a ⊓ wall Y b := by
  obtain ⟨A,rfl⟩ := present X a
  obtain ⟨B,rfl⟩ := present X b
  exact post_same _ (.of_forall fun i => (d.c i).wr_inf ..)

@[gcongr] theorem wall_le {a b : Patch X} (h : a ≤ b) : wall Y a ≤ wall Y b :=
  box_le h le_rfl

@[simp] theorem post_wall (A) : post _ (X.frame Y A) = wall Y (post X A) := rfl

omit [Rich Y] in
def Pure := ∀ᶠ i in d.U.f, (d.g i).rank (Y.wire i) = Y.unit i

variable {Y}

omit [Rich Y] in
theorem pure_weighs (h : Y.Pos) (k : Pure Y) : Y.Weighs 1 := by
  refine ⟨h,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [h,k] with i hi ki using (by rw [ki, div_self hi.ne'])

omit [Rich X] [Rich Y] in
theorem Pure.mul (h : Pure X) (k : Pure Y) : Pure (X*Y) := by
  filter_upwards [h,k] with i hi ki
  exact ((d.g i).isRank.tensor ..).trans (congrArg₂ (· * ·) hi ki)


theorem Pure.wall (h : Pure Y) (a b : Patch X) : toll (wall Y a) (wall Y b) = toll a b := by
  obtain ⟨A,rfl⟩ := present X a
  obtain ⟨B,rfl⟩ := present X b
  apply Bud.lot_congr
  filter_upwards [up Y, h] with i hi hi'
  change gap ((d.c i).wr ..) ((d.c i).wr ..) / (_ * (X.unit i * Y.unit i)) = _
  change (d.c i).rank _ = _ at hi'
  rw [Palet.gap_wr, hi', ←mul_assoc, mul_div_mul_right _ _ hi.ne']

omit [Rich X] in
theorem battery (h : Tariff.Battery X) : Pure X :=
  (h.rank.and h.one).mono fun _ hi => hi.1.trans hi.2.symm

omit [Rich X] in
theorem rich_bat (hd : d.Open) (h : Tariff.Battery X) : Rich X :=
  rich_of X hd (pure_weighs (h.one.mono fun _ hi => by rw [hi]; exact zero_lt_one) (battery h))

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
