module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Comparison

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

open CAT
open scoped unitInterval

abbrev Duo := ℝ × ℝ
abbrev Four := Duo × Duo

def domain : Set Four := {x | x.1.1 ≤ x.2.1}

lemma blend_mem {x y : Four} (hx : x ∈ domain) (hy : y ∈ domain) (t : I) :
    blend x y t ∈ domain :=
  add_le_add
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left hy t.2.1)

def turn (x : Four) : Four :=
  ((x.1.1, x.2.2), (x.2.1, x.1.2))

def side (x : Four) : ℝ := x.1.2 - x.2.2

lemma side_blend (x y : Four) (t : I) :
    side (blend x y t) = blend (side x) (side y) t := by
  simp only [side, blend_fst, blend_snd]
  simp only [blend, smul_eq_mul]
  ring

structure Tent (X Y : Type*) where
  rate : ℝ
  single : Duo → X
  pair : Four → Y
  roof : Four → Y

namespace Tent

variable {X Y : Type*}

def area (T : Tent X Y) : Form Duo :=
  (Form.line (T.rate/2)).add (Form.line (T.rate/2))

def volume (T : Tent X Y) : Form Four :=
  T.area.add T.area

lemma area_d (T : Tent X Y) (x y : Duo) :
    T.area.d x y = T.rate/2 * (x.1-y.1)^2 + T.rate/2 * (x.2-y.2)^2 :=
  rfl

lemma volume_d (T : Tent X Y) (x y : Four) :
    T.volume.d x y = T.area.d x.1 y.1 + T.area.d x.2 y.2 :=
  rfl

lemma volume_turn (T : Tent X Y) (x y : Four) :
    T.volume.d (turn x) (turn y) = T.volume.d x y := by
  simp only [volume_d, area_d, turn]
  ring

variable [MetricSpace X] [MetricSpace Y]

structure Base (T : Tent X Y) : Prop where
  reversal (a b c d : ℝ) :
    dist (T.single (b,a)) (T.single (d,c)) =
      dist (T.single (a,b)) (T.single (c,d))
  left (a b c : Duo) :
    dist (T.pair (a,c)) (T.pair (b,c)) = dist (T.single a) (T.single b)
  right (a b c : Duo) :
    dist (T.pair (a,b)) (T.pair (a,c)) = dist (T.single b) (T.single c)
  west ⦃x : Four⦄ :
    x ∈ domain → x.1.2 ≤ x.2.2 → T.roof x = T.pair x
  east ⦃x y : Four⦄ :
    x ∈ domain → y ∈ domain → x.2.2 ≤ x.1.2 → y.2.2 ≤ y.1.2 →
    dist (T.roof x) (T.roof y) = dist (T.pair (turn x)) (T.pair (turn y))

structure Full (T : Tent X Y) : Prop where
  single : ∀ x y, Exact T.area T.single x y
  pair : ∀ x y, Exact T.volume T.pair x y
  roof ⦃x y : Four⦄ :
    x ∈ domain → y ∈ domain → Exact T.volume T.roof x y

def Ortho (T : Tent X Y) : Prop :=
  ∀ x y, dist (T.pair x) (T.pair y) ^ 2 =
    dist (T.single x.1) (T.single y.1) ^ 2 +
    dist (T.single x.2) (T.single y.2) ^ 2

variable {T : Tent X Y}

def probe : Four := ((0,0),(0,1))

structure Warm (T : Tent X Y) : Prop where
  single : Cheap Set.univ T.area T.single
  pair : Cheap Set.univ T.volume T.pair
  roof : Cheap domain T.volume T.roof
  top (a b c : ℝ) :
    dist (T.single (a,b)) (T.single (a,c)) ^ 2 = T.rate/2 * (b-c)^2
  test :
    dist (T.roof probe) (T.roof (turn probe)) =
    dist (T.pair probe) (T.pair (turn probe))

lemma Base.chambers (b : T.Base) (h : ∀ x y, Exact T.volume T.pair x y) :
    Chambers domain T.volume T.roof side where
  west _ _ hx hy sx sy := by
    rw [Exact, b.west hx (sub_nonpos.mp sx), b.west hy (sub_nonpos.mp sy)]
    exact h _ _
  east _ _ hx hy sx sy := by
    rw [Exact, b.east hx hy (sub_nonneg.mp sx) (sub_nonneg.mp sy), h, volume_turn]
  cut _ _ hx hy sx sy := by
    obtain ⟨t, h0, h1, ht⟩ := secant sx sy
    exact ⟨t, h0, h1, blend_mem hx hy t, by rwa [side_blend]⟩

variable [Space X] [Space Y]

structure Cold (T : Tent X Y) : Prop where
  single : Straight T.single
  roof ⦃x y : Four⦄ :
    x ∈ domain → y ∈ domain → x.1.2 ≤ x.2.2 → y.2.2 ≤ y.1.2 →
    ∀ t : I, T.roof (blend x y t) = chord (T.roof x) (T.roof y) t
  wire (a b : ℝ) :
    dist (T.single (a,a)) (T.single (b,b)) ^ 2 = T.rate * (a-b)^2

lemma Full.cold (h : T.Full) : T.Cold where
  single := straight_of_exact h.single
  roof _ _ hx hy _ _ t :=
    Cheap.chord (fun _ _ hx hy => le_of_eq (h.roof hx hy))
      hx hy (h.roof hx hy) t (blend_mem hx hy t)
  wire a b := by rw [h.single, area_d]; ring

lemma Warm.full (w : T.Warm) (b : T.Base) : T.Full := by
  have one : ∀ x y, Exact T.area T.single x y := by
    refine axes w.single (fun a c d => ?_) w.top
    rw [b.reversal]
    exact w.top ..
  have two : ∀ x y, Exact T.volume T.pair x y := by
    refine axes w.pair ?_ ?_
    · intros; rw [b.left]; exact one _ _
    · intros; rw [b.right]; exact one _ _
  refine ⟨one, two, ?_⟩
  have pw : probe ∈ domain := le_refl (0:ℝ)
  have pe : turn probe ∈ domain := le_refl (0:ℝ)
  intro x y hx hy
  refine (b.chambers two).propagate w.roof pw pe
    (by norm_num [side, probe]) (by norm_num [side, turn, probe]) ?_ hx hy
  rw [Exact, w.test]
  exact two _ _

/-! ## Cold computation

Measure a plane displacement by striding to the wall and measuring
instead the next stride on the other side.
-/

lemma Cold.pair (c : T.Cold) (b : T.Base) : Straight T.pair :=
  c.single.product b.left b.right

private def price (T : Tent X Y) (a u : ℝ) : ℝ :=
  dist (T.single (0,0)) (T.single (a,u)) ^ 2

private lemma neg_price (c : T.Cold) (a u : ℝ) :
    price T (-a) (-u) = price T a u := by
  unfold price
  rw [dist_comm]; congr 1
  exact c.single.step _ _ _ _ (by ext <;> simp)

private lemma divide_pos (c : T.Cold) (b : T.Base) (o : T.Ortho) (a u : ℝ)
    (hu : 0 ≤ u) :
    price T a u = price T a 0 + price T u 0 := by
  let d := |a|
  let x : Four := ((-a,-u),(d,0))
  let m : Four := ((0,0),(d,0))
  let y : Four := ((a,u),(d,0))
  have hx : x ∈ domain := neg_le_abs a
  have hy : y ∈ domain := le_abs_self a
  have hm : m ∈ domain := abs_nonneg a
  have lx : x.1.2 ≤ x.2.2 := neg_nonpos.mpr hu
  have ly : y.2.2 ≤ y.1.2 := hu
  have hmid := c.roof hx hy lx ly halfTime
  have h : blend x y halfTime = m := by
    simp only [x, m, y, blend_pair, blend_same]
    simp [blend]; constructor <;> ring
  rw [h] at hmid
  have e : dist (T.roof x) (T.roof m) = dist (T.roof m) (T.roof y) := by
    rw [hmid, dist_comm, dist_chord_left, dist_chord_right, coe_halfTime]
    ring
  rw [b.east hm hy le_rfl ly, b.west hx lx, b.west hm le_rfl, b.left] at e
  rw [← neg_price c a u]
  rw [price, dist_comm, e, o]
  apply congrArg ((dist (T.single (0,0)) (T.single (a,0)) ^ 2) + ·)
  rw [price, b.reversal 0 0 0 u] -- RHS reversal
  exact congrArg (· ^ 2) (c.single.step _ _ _ _ (by ext <;> simp [turn, m, y]))

private lemma divide (c : T.Cold) (b : T.Base) (o : T.Ortho) (a u : ℝ) :
    price T a u = price T a 0 + price T u 0 := by
  cases le_total 0 u with
  | inl h => exact divide_pos c b o a u h
  | inr h =>
    rw [← neg_price c a u, ← neg_price c a 0, ← neg_price c u 0, neg_zero]
    exact divide_pos c b o (-a) (-u) (neg_nonneg.mpr h)

lemma Cold.full (c : T.Cold) (b : T.Base) (o : T.Ortho) : T.Full := by
  have p (a : ℝ) : price T a 0 = T.rate/2 * a^2 := by
    have h := divide c b o a a
    rw [price, c.wire] at h
    linarith only [h]
  have one : ∀ x y, Exact T.area T.single x y := by
    intro x y
    rw [Exact, area_d, ← p, ← p, ← divide c b o, price, dist_comm (T.single x)]
    rw [c.single.step y x (0,0) (x.1-y.1,x.2-y.2) (by ext <;> simp)]
  have two : ∀ x y, Exact T.volume T.pair x y := by
    intro x y
    rw [Exact, volume_d, o, one, one]
  refine ⟨one, two, fun _ _ hx hy => (b.chambers two).straight ?_ hx hy⟩
  exact fun _ _ hx hy lx ly => c.roof hx hy (sub_nonpos.mp lx.le) (sub_nonneg.mp ly.le)

/-! ## MidpointBound synthesis

Interpolate between opposite-chamber products of wires.
Reverse the second factor, average with swap. This produces a
doubled signed interval. Repeating symmetries allows both signs.
-/

lemma Cold.duplicate (c : T.Cold) (b : T.Base)
    (P : Y → Prop)
    (mid : ∀ x y, P x → P y → P (chord x y halfTime))
    (swap : ∀ x y, P (T.pair (x,y)) → P (T.pair (y,x)))
    (flip : ∀ x a d, P (T.pair (x,(a,d))) → P (T.pair (x,(d,a))))
    (w : ∀ a d, P (T.pair ((a,a),(d,d))))
    (e : ∀ a d, a ≤ d → P (T.roof ((a,d),(d,a))))
    (p q : ℝ) :
    P (T.pair ((p,q),(p,q))) := by
  have main (p q : ℝ) (lp : p ≤ q) : P (T.pair ((p,q),(p,q))) := by
    let a := (3*p-q)/2
    let d := (3*q-p)/2
    let u := (p+q)/2
    have h : a ≤ d := by dsimp [a,d]; linarith
    let x : Four := ((a,a),(d,d))
    let y : Four := ((a,d),(d,a))
    let m : Four := ((a,u),(d,u))
    have hx : x ∈ domain := h
    have hy : y ∈ domain := h
    have hm : m ∈ domain := h
    have eq : blend x y halfTime = m := by
      ext <;> simp only [x,y,m, blend_fst, blend_snd] <;>
        simp [blend, u, a, d] <;> ring
    have v := c.roof hx hy h h halfTime
    rw [eq, b.west hm le_rfl, b.west hx h] at v
    have gm : P (T.pair m) := v.symm ▸ mid _ _ (w a d) (e a d h)
    have gf := flip (a,u) d u gm
    have gt := mid _ _ gf (swap _ _ gf)
    rw [← c.pair b] at gt
    have diag : blend (((a,u),(u,d)) : Four) ((u,d),(a,u)) halfTime =
        ((p,q),(p,q)) := by
      ext <;> simp only [blend_fst, blend_snd] <;>
        simp [blend, u, a, d] <;> ring
    rwa [diag] at gt
  rcases le_total p q with l | l
  · exact main p q l
  · exact flip _ _ _ (swap _ _ (flip _ _ _ (main q p l)))

end Tent

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment
