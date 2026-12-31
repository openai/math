module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Pilot
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Glass
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Dim.Cold
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Handy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-!
# Pilot theorem

Low readings always accessible: add a static prefix reading
to the initial one. Station tests using temperature lens comparisons.
For lower bound, test against full cooling; if total entropy budget
is small, the center cannot be too weak.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands
open Logic.Langlands.Pulse ArithmeticGeometry.Langlands.Pack Real Veil

variable {K : Type}

section
variable {L : Mill} {a : Pad K} [NeZero a.radix] (w : Pilot L a)

def top (b : Band) (k : ℕ) (i : (w.lo b).pane) :=
  (Veil.head a k).trans (Veil.all (w.v b i))

lemma low_cost_eq (b : Band) (k : ℕ) (i : (w.lo b).pane)
    (wks : L.Works) (c : w.C.Valid)
    (g : ∀ j l, (w.v b j).get = (w.v b l).get) :
    w.deck.x b k = (L.slot _ b).run (.left ..) (w.hide b) +
      (L.slot _ b).play (w.C.tag (top w b k i) (temp a)) := by
  have law := wks.sound.toSlotLaw
  unfold Pilot.deck Pilot.hide
  rw [← (w.lo b).paint_const law (w.C.tag ..), ← Pixel.paint_run _ law,
    ← Pixel.paint_add _ law]
  apply congrArg ((w.lo b).paint L.F)
  funext j
  rw [low_eq c, show Veil.all _ = (w.v b j).trans (.left ..) from rfl,w.C.tag_trans]
  congr 1
  apply c.tag_eq_hot (temp_nonneg a)
  intro x y
  unfold top Veil.all
  simp only [Port.get_trans,g j i]

lemma low_done (b : Band) (wks : L.Works) (c : w.C.Valid) : w.deck.x b a.layers = 0 := by
  change (w.lo b).paint L.F _ = _
  simp only [low_end c, Pixel.paint_zero _ wks.sound.toSlotLaw]
  rfl

end

lemma backlog [Scope] {x : ∀ [Tick], ℝ} {X : ℝ} [Clock]
    {A : ∀ [Tick], Alphabet}
    (u : glim (x^2 * log (Nat.card A)) ≤ uf.std X) :
    Moderate base (glim (x^2 * log (Nat.card A))) :=
  (limited_std X).moderate.of_le (by
    pulse; exact mul_nonneg (sq_nonneg _) (log_nonneg (by
      exact_mod_cast Nat.card_pos (α := A)))) u

namespace Steers
variable [NormedField K] [Scope] [Clock]
    {T : ∀ [Tick], ℝ} {phase : PhaseBase K} {s : Seq K}
    {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pad K} [∀ [Tick], NeZero a.radix]
    {w : ∀ [Tick], Pilot L a} (h : Steers T phase s w)
include h

lemma valid : Often a.Valid := h.test.valid

lemma low_cost {b : ∀ [Tick], Band} (hb : Docked (2*T) b)
    (k : ∀ [Tick], ℕ) :
    Cheap (w.deck.x b k) := by
  let i : ∀ [Tick], (w.lo b).pane := Classical.ofNonempty
  have m := mild_tag h.climate (top w b k i) (t := temp a) (backlog (X := 1) (by
    pulse [h.valid] with v
    exact (mul_le_mul_of_nonneg_left (select_log_le v _) (sq_nonneg _)).trans_eq
      (temp_scale v)))
  have bench := (h.bench hb).1
  refine (((h.hide hb).run (.left ..)).add (m.handy_play h.works bench)
    h.works bench).cheap.congr (hazy_of_eq ?_)
  pulse [h.works,h.climate,h.get hb] with wks c g
  exact (low_cost_eq w b k i wks c g).symm

lemma err (d : ℝ) : ink (d * exp (-a.margin/4)) = 0 := by
  have g := between.trans (credit.trans h.limit)
  have n : Negligible base ((glim T).exp)⁻¹ :=
    (negligible_inv (ex_pos _).ne').mpr g.not_moderate
  have m : glim T ≺ₙ glim a.margin := h.test.margin
  have pos : 0 ≤ glim a.margin := by pulse [h.valid] with v; exact v.margin.le
  have n' : Negligible base (glim (exp (-a.margin/4))) := n.mono (leO_of_abs_le (by
    pulse [((limited_std 4).mul_ltO m).lt pos] with e
    rw [abs_of_pos (exp_pos _),← exp_neg]
    exact (exp_le_exp.mpr (by linarith only [e])).trans (le_abs_self _)))
  have eq : glim (d * exp (-a.margin/4)) = uf.std d * glim (exp (-a.margin/4)) := by pulse; rfl
  rw [ink_eq_zero,eq]
  exact (limited_std d).moderate.mul_negligible n'

theorem enabled [EN.PredictionResults] : Enabled T phase s w.deck where
  toGround := h.toGround
  low := by intro b hb k _; exact h.low_cost hb k
  high := by intro b hb θ hp; exact h.ask hb hp
  clear _ := hazy_of_eq (by
    pulse [h.works,h.climate] with g v; exact low_done _ _ g v)
  crossing {b c} hb hc {p} hz ha {k} _ {θ} hp := by
    have onP : Often ((shot .low p).On (b.shape L.D .low) (c.shape L.D .high)) := by
      pulse [h.good,hz,hb.good,hc.good] with g z l m
      exact ⟨⟨(g p z).1,Nat.zero_lt_one⟩,l.short _ _,m.short _ _⟩
    have fw := h.forwards hb hc hz hp
    refine ⟨ink_le ?_,fun t => ?_,fun r => ?_⟩
    · pulse [h.works,onP,ha,h.climate,h.valid] with g e d v u
      rw [neg_div]
      exact hit_worst g e d (w.lo b) (w.hi c) v u (w.v b) (w.f c θ) k
    · refine (h.err (-24)).ge.trans (ink_le ?_)
      pulse [h.works,onP,ha,h.climate,h.valid,fw,t] with g e d v u f t
      rw [neg_mul]
      exact hit_stops g e d (w.lo b) (w.hi c) v u (w.v b) (w.f c θ) f t
    · refine Hazy.symm (hazy_gap2.mpr (le_antisymm
        ((ink_le ?_).trans (h.err 48).le) (gap2_nonneg ..)))
      pulse [h.works,onP,ha,h.climate,h.valid,fw,r] with g e d v u f r
      obtain ⟨z,r⟩ := r
      exact add_reads (k := ⟨k,z⟩) g e d (w.lo b) (w.hi c) v u (w.v b) (w.f c θ) f r

theorem visible {X : ℝ} (budget : Often (log (Nat.card w.Core) + 2*a.depth ≤ X*a.size))
    {N : ℕ} [NeZero N] {b : ∀ [Tick], Fin N → Band} (dim : Dim T b w.deck) :
    N ≤ 4*X := by
  have price : glim ((-temp a)^2 * log (Nat.card w.deck.A)) ≤ uf.std X := by
    pulse [budget,h.valid] with g v
    rw [neg_sq]
    calc
      _ ≤ (temp a)^2 * (X*a.size) :=
        mul_le_mul_of_nonneg_left ((label_log v).trans g) (sq_nonneg _)
      _ = X := by rw [mul_left_comm,temp_scale v,mul_one]
  refine dim.cold h.works (mild_tag h.climate (.refl w.deck.A) (backlog price)) ?_ ?_
  · rw [power_tag h.climate]
    exact (ink_le price).trans_eq (ink_std X)
  intro u hu
  have mass := (h.bench hu).1.mass_pos h.works
  rw [dot_pair]
  refine ink_one.ge.trans (ink_le ?_)
  pulse [h.climate,h.valid,works_slot h.works,mass] with c v g m
  let z := fun i => low w.C (w.v u i) 0
  rw [Climate.tag_refl]
  let t := w.C.thermal (Label a w.Core) (-temp a)
  change 1 ≤ ((w.lo u).paint L.F z).pair ((L.F.slot (u.shape L.D .low)).play t)
  rw [← (w.lo u).paint_const g t,Pixel.pair_paint _ g]
  have eq (i) : (z i).pair t = 1 := by
    rw [← Score2.pairing_eq]
    exact low_thermal c v (v := w.v u i)
  simp only [eq, mul_one, Pixel.sum_wt _ g m]
  exact le_rfl

end Steers

public theorem helm [EN.PredictionResults] : Helm where
  pilot h := ⟨h.enabled,h.visible⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
