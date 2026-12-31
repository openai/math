module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Window
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepKit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BalanceOps
import OAI.Logic.Langlands.Pulse.GlimRules

/-!
# Properties of working windows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse Real

variable [Scope]
variable {M : Mission} {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}

theorem World.good_zone (w : World L P)
    {g : ∀ [Tick], ℝ} (h : Huge (glim g)) :
    Often (∀ p, zone g p → M.good p) := by
  let f (p : Nat.Primes) := log p.val
  obtain ⟨B,hB⟩ := (w.good.image f).bddAbove
  pulse [(limited_std (B+2)).lt h] with hb
  intro p hp
  by_contra e
  have : log p.val ≤ B := hB (Set.mem_image_of_mem f e)
  linarith [(abs_le.mp hp).1]

lemma World.climate (w : World L P) : Often L.C.Valid := by
  pulse [w.valid] with g; exact g.climate

variable [Clock] {b c : ∀ [Tick], Band} {s : ∀ [Tick], Side}

lemma Tunnel.flip (t : Tunnel s b c) : Tunnel s.flip c b where
  left := t.right
  right := by simp only [Side.flip_flip]; exact t.left

lemma Tunnel.delay_fee (t : Tunnel s b c) (hb : Window b) (hc : Window c) :
    Negligible fuel (glim (exp (-(Band.gap s b c)))) := by
  have : glim (exp (-(Band.gap s b c))) =
      glim (b.other s / c.m) * glim (c.other s.flip / b.m) := by
    pulse [hb.good,hc.good] with g g'; exact ratio_product _ _ rfl g g'
  rw [this]
  exact t.left.mul_moderate t.right.moderate

lemma Tunnel.gap (t : Tunnel s b c) (hb : Window b) (hc : Window c) :
    Huge (glim (Band.gap s b c)) := by
  rw [huge_iff]
  intro n
  have e := (limited_std (exp n)).mul_infinitesimal (t.delay_fee hb hc).infinitesimal
  pulse [LtO.lt e zero_le_one] with h
  rw [← exp_add, exp_lt_one_iff] at h
  linarith

lemma World.link (w : World L P) (t : Tunnel s b c)
    (hb : Window b) (hc : Window c) : Linked L.toMill s b c where
  left := t.left
  right := t.right
  threshold := by
    pulse [(w.threshold.add limited_one).lt (t.gap hb hc)] with h
    exact h.le
  good := by
    pulse [w.good_zone (t.gap hb hc),w.valid] with f v
    exact fun p hp => v.good p (f p hp)

/-- A moderately-priced real budget. -/
def Price (b : ∀ [Tick], Band) (s : ∀ [Tick], Side) (f : ∀ [Tick], ℝ) : Prop :=
  Moderate rate (glim (f / b.vol s))

lemma Price.add {f g : ∀ [Tick], ℝ} (h : Price b s f) (e : Price b s g) :
    Price b s (f+g) := by
  unfold Price
  simp only [add_div, glim_add]
  exact Moderate.add h e

lemma Price.mul {r f : ∀ [Tick], ℝ} (h : Price b s f) (m : Moderate rate (glim r)) :
    Price b s (r*f) := by
  unfold Price
  simp only [mul_div_assoc, glim_mul]
  exact m.mul h

lemma Price.mono {f g : ∀ [Tick], ℝ} (h : Price b s f)
    (m : Often (0 ≤ g ∧ g ≤ f)) : Price b s g := by
  refine Moderate.mono h (leO_of_abs_le ?_)
  pulse [m] with k
  rw [abs_div, abs_div]
  exact div_le_div_of_nonneg_right (by rw [abs_of_nonneg k.1]; exact k.2.trans (le_abs_self _))
    (abs_nonneg _)

lemma Window.vol (hb : Window b) (s : ∀ [Tick], Side) :
    Price b s (b.vol s) := by
  have : glim (b.vol s / b.vol s) = 1 := by
    pulse [hb.good] with g; exact div_self (g.vol_pos _).ne'
  unfold Price
  exact this.symm ▸ moderate_one

lemma Window.price (hb : Window b) (s : ∀ [Tick], Side) (C : ℕ)
    {r : ∀ [Tick], ℝ} (m : Moderate rate (glim r)) :
    Price b s (b.cost s C r) := by
  unfold Price
  have : glim (b.cost s C r / b.vol s) = glim (((1+r) * b.w⁻¹)^C) := by
    pulse [hb.good] with g
    rw [Band.cost, mul_div_cancel_left₀ _ (g.vol_pos _).ne',div_eq_mul_inv]
  rw [this]
  rw [glim_pow,glim_mul,glim_add,glim_one]
  exact ((moderate_one.add m).mul hb.width).pow _

lemma Window.row (hb : Window b) (i : ∀ [Tick], Row) : Window (b.cell i) where
  good := by pulse [hb.good] with g; exact g.cell _
  width := by
    simp only [Band.cell, inv_div]
    simp only [div_eq_mul_inv, glim_mul]
    exact moderate_row.mul hb.width

lemma World.bench (w : World L P) (hb : Window b) (s : ∀ [Tick], Side) :
    Bench L.toMill s b where
  good := hb.good
  width := hb.width
  reg := by
    pulse [w.valid,hb.good] with v g; exact v.regular s g
  energy := (hb.price s M.C (r := 0) moderate_zero).mono (by
    pulse [w.valid,hb.good] with v g; exact ⟨Shape.energy_nonneg _,v.budget s g⟩)

lemma World.travel (w : World L P) (hb : Window b) (s : ∀ [Tick], Side) :
    Journey L.toMill s b where
  toBench := w.bench hb s
  row i := w.bench (hb.row i) s

lemma World.price (w : World L P) (hb : Window b) (s : ∀ [Tick], Side) :
    Price b s ((L.X s b).mass * (L.X s b).otherMass) := by
  refine ((hb.vol s).mul (r := 2) (limited_std 2).moderate).mono ?_
  pulse [w.works,hb.good] with k g
  refine ⟨mul_nonneg (Shape.mass_nonneg _) (Shape.otherMass_nonneg _), ?_⟩
  rw [Stage.X,k.law.mass g,Band.vol,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (k.law.other g s) g.mp.le

lemma Asphalt.price (w : Asphalt L P) (hb : Window b) (s : ∀ [Tick], Side) :
    Price b s (∑ i, ((L.pix s b).shape i).energy) :=
  (hb.price s M.C w.budget).mono (by
    pulse [w.mesh,hb.good] with m g
    exact ⟨Finset.sum_nonneg (fun i _ => Shape.energy_nonneg _),m.cost s g⟩)


variable {A : ∀ [Tick], Alphabet}

/-- An ink-close stub at cap gives cheapness. -/
theorem handy_of_stub (hb : Window b) {x : ∀ [Tick], (L.slot s b).Flag A}
    (h : Mild x)
    {price err : ∀ [Tick], ℝ} (p : Price b s price) (e : Negligible base (glim err))
    (a : Often (L.Stub s b price cap err x)) : Handy x := by
  unfold Stage.Stub at a
  obtain ⟨y,r⟩ := Often.choose a
  refine ⟨h,h.tame,y,?_,?_,?_⟩
  · rw [hazy_iff]
    refine e.mono (leO_of_abs_le ?_)
    pulse [r] with g
    rw [abs_of_nonneg dist_nonneg]
    exact g.2.2.trans (le_abs_self _)
  · unfold Fits
    pulse [r] with g; exact g.1
  · refine Costs.of_ratio ?_ p ?_
    · pulse [hb.good] with g; exact g.vol_pos _
    · pulse [r] with g; exact g.2.1

/-- Mesh-based cheapness. -/
theorem Asphalt.handy (w : Asphalt L P) (hb : Window b) (s : ∀ [Tick], Side)
    {x : ∀ [Tick], L.pane s b → L.S.Flag A}
    (h : Mild ((L.pix s b).paint L.F x)) :
    Handy ((L.pix s b).paint L.F x) := by
  refine ⟨h,h.tame,_,h.clip wide_cap,?_,?_⟩
  · unfold Fits; pulse; exact Score.inRange_clip _ (by linarith [cap_ge])
  · have m : Moderate rate (glim (2 * cap)) := by
      rw [glim_mul,glim_cap]; exact (limited_std 2).moderate.mul moderate_self
    refine Costs.of_ratio (w.bench hb s).volume
      (((w.price hb s).add (w.toWorld.price hb s)).mul m) ?_
    pulse [w.valid,w.mesh,hb.good] with v k g
    exact Pixel.toll_clip_paint_le _ v.sound.toSlotLaw (v.regular s g)
      (k.regular s g) (by linarith [cap_ge]) x

/-- Mesh-based cheapness for pointwise mild flags. -/
theorem Asphalt.handy_paint (w : Asphalt L P) (hb : Window b) (s : ∀ [Tick], Side)
    {x : ∀ [Tick], L.pane s b → L.S.Flag A}
    (h : ∀ i : ∀ [Tick], L.pane s b, Mild (x i)) :
    Handy ((L.pix s b).paint L.F x) :=
  w.handy hb s (Mild.paint _ (works_slot w.works) h)

theorem Window.cost_cap (hb : Window b) (s : ∀ [Tick], Side) (k : ℕ) :
    Price b s (b.cost s k cap) := hb.price s k (by rw [glim_cap]; exact moderate_self)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
