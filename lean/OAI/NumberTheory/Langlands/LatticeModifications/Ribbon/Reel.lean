module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Skewer
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot.OpenSlot

/-!
# Ribbon rails

We make ready-to-use sleeve rails. The inputs are duty for one
yaw ray and the basic sticker sweep for that slot.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Supply Wall Filter Rees Rees.Bracket Sleeve
open scoped Topology Ac

variable {r : Roster} {S : Wall.Shape r} {I : Type} {M : Machine I}
    {x y : Pod S M} {v : Arena S M}
    {H : Heart} {K : Type}
    (B : Bourse x y H K) (p : Duo x y v) (P : High v) (R : Crown v)

/-- Yaw embedding of a slot at this station. -/
def enter (b : Bool) : (Seat.arm x y b).P.Yaw →+ v.m.Q.Yaw :=
  match b with
  | false => p.left.map.yaw.toAddMonoidHom
  | true => p.right.map.yaw.toAddMonoidHom

variable (b : Bool)

lemma pose_cost (X Y : Qty) (a) :
    (Seat.pose x y b X Y a).cost = X+Y := by cases b <;> rfl

lemma stand_pose (X Y : Qty) (a) :
    stand p (Seat.pose x y b X Y a) = enter p b a := by
  cases b
  · change _ + p.right.map.yaw 0 = _
    rw [map_zero,add_zero]; rfl
  · change p.left.map.yaw 0 + _ = _
    rw [map_zero,zero_add]; rfl

variable {B p P R b} {X Y : Qty} {h : ℚ}

lemma pose_beat {a} (fit : (Seat.pose x y b X Y a).Fits p h) {s : ℚ} (n : 0 ≤ s) :
    (Seat.pose x y b X Y (a + beat _ s)).Fits p h := by
  cases b
  · exact ⟨Or.inr rfl, beat_margin fit.left n, fit.right⟩
  · exact ⟨Or.inl rfl, fit.left, beat_margin fit.right n⟩

lemma margin_width {e} (fit : Rees.Margin x h e) :
    x.F.supports e.width := by
  rw [← sub_add_cancel e.width (h • x.F.extend x.H)]
  exact fit.1.add (by rw [← map_smul]; exact x.F.supports_extend _)

lemma pose_support {a} (fit : (Seat.pose x y b X Y a).Fits p h) :
    x.F.supports X ∧ y.F.supports Y := by
  cases b <;> exact ⟨margin_width fit.left, margin_width fit.right⟩


/-- The sweep needed at a single slot of the station. -/
def Swept (B : Bourse x y H K) (p : Duo x y v) (b : Bool) {T : Type*}
    (fee : (Seat.arm x y b).P.Yaw → T → ℝ) (W : ℝ) (h : ℚ) : Prop :=
  ∀ {X Y A g E c}, Slot v.wharf.st A g (X+Y) E c →
    Sweep B (.word A E) (Seat.pose x y b X Y) (fun a => (Seat.pose x y b X Y a).Fits p h) fee W

lemma sticker {X Y A g E c} (slot : Slot v.wharf.st A g (X+Y) E c) :
    Spool (B := M) v.wheel (X+Y) (.word A E) c :=
  ⟨A,g,E,rfl,slot.lit.toOrdMark,slot.lit.roleSpare,slot.fare,slot.tends⟩

lemma valid {X Y A g E c} (slot : Slot v.wharf.st A g (X+Y) E c)
    {a} (fit : (Seat.pose x y b X Y a).Fits p h) :
    Open p h ((Seat.pose x y b X Y a).bracket (.word A E)) :=
  Slot.opened (by rw [pose_cost]; exact slot) fit

theorem rail [Serre.Available.{0}]
    (vld : B.Valid p P R) (hh : 0 < h)
    (open_live : ∀ {a}, Open p h a → ∀ j : Window h, v.head.Live (tag p a j))
    {earn : Qty → ℚ → ℚ → ℝ}
    {σ : Type} {O : Pillar.Orchard σ} {card : O.Prices (Seat.arm x y b).P}
    {ray : ℚ → (Seat.arm x y b).P.Yaw} {n : ℕ} {d : ℚ} {W : ℝ}
    (pos : 0 < d) (win : W ≤ (d : ℝ)*n*card.depth)
    (u : Hue card ray n)
    (sw : Swept B p b (toll card) W h)
    (pay : Duty v P R earn (fun s => enter p b (ray s)) (enter p b (beat _ (d*n))) d)
    (income : Qty → Qty → ℚ → ℝ)
    (eq : ∀ {X Y}, x.F.supports X → y.F.supports Y → earn (X+Y) h = income X Y) :
    Rail B p P h d b ray income := by
  constructor
  intro X Y z safe A g E c slot
  obtain ⟨nn,fits⟩ := safe
  let sketch := Seat.pose x y b X Y
  have dn : 0 ≤ d*n := mul_nonneg pos.le (Nat.cast_nonneg _)
  have bumps {s} (hs : Room d z s) := pose_beat (fits s hs) dn
  have step := (sw slot).step u pos.le win (fits _) bumps
  obtain ⟨l,r⟩ := pose_support (fits 0 ⟨le_rfl, add_nonneg nn (by positivity)⟩)
  rw [← eq l r]
  have spot {a} (fit : (sketch a).Fits p h) :
      Spot p h (.word A E) (sketch a) (X+Y) (enter p b a) :=
    ⟨valid slot fit,open_live (valid slot fit),pose_cost ..,stand_pose ..⟩
  obtain ⟨down,knit⟩ := dance vld (sticker slot) pos nn pay
    (fun hs => spot (fits _ hs))
    (fun hs => by rw [← map_add]; exact spot (bumps hs))
    step ⟨h,hh,le_rfl⟩
  exact ⟨fun hs => valid slot (fits _ hs),down,knit⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
