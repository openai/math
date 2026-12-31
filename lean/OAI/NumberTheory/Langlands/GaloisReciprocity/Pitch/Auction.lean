module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Canvas.Vision
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Facets
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Board sampling in a scale family

Any successful projection suffices: it compares well in all passive
extensions against further successes there, so in the transfer argument
we need not satisfy all lens tests by a single sample.
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Langlands
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

/-- Basic board laws, grouped here including some consequences of Sound
and the sampling theorem. -/
structure Works (g : Geo) : Prop where
  sound : g.F.Sound
  sampling : g.F.Sampling
  reduction {A} (X) (x y : g.F.board.Flag A) :
    dist ((g.F.reduce X).flag x) ((g.F.reduce X).flag y) ≤ dist x y
  free {A} (F : g.S.Flag A) {M} : F.InRange (-M) M →
    (g.F.cost .high).pay (g.F.board.play F) ≤ 0
  nonneg {A} {z : g.F.board.Flag A} {M} : z.InRange (-M) M → 0 ≤ (g.F.cost .high).pay z
  run {A B} (p : Port A B) {z : g.F.board.Flag A} {M} : z.InRange (-M) M →
    (g.F.cost .high).pay (g.F.board.run p z) ≤ (g.F.cost .high).pay z

variable {I : Type} {U : UFrame I} {s : Frame U} {g : I → Geo} {H : I → Box}
  {A B : I → Alphabet}

/-- Fixed high-panel sampler parameters. -/
structure Market (s : Frame U) (g : I → Geo) (H : I → Box) where
  canvas : ∀ i, Canvas (g i) (H i)
  R : I → ℝ
  δ : I → ℝ
  works : ∀ᶠ i in U.f, Works (g i)
  radius : Moderate s.M (U.cls R)
  small : Negligible s.M (U.cls δ)

lemma Back.change {q q' : (above g H).Flags A} {z : Base g A}
    (h : Back s H q z) (hc : s.Close q q') : Back s H q' z where
  norm := h.norm.trans (hc.hd .rfl)
  pairing D hd := (hc.symm.hp_left (hd.sized.play _)).trans (h.pairing D hd)
  movement f k := (h.movement f k).trans
    ((hc.run f).hd ((hc.run f).run (fun i => (k i).port)))

namespace Market

variable (m : Market s g H)

include m in
lemma sound : ∀ᶠ i in U.f, (g i).F.Sound := m.works.mono (fun _ hi => hi.sound)

/-- Offer a point to the sampler. -/
abbrev Bid (q : (above g H).Flags A) :=
  ∀ᶠ i in U.f, (m.canvas i).Ready (m.R i) (q i) (s i) (m.δ i)

/-- Any success, on the board level. -/
structure Sale (q : (above g H).Flags A) (z : Base g A) : Prop where
  bid : m.Bid q
  win : ∀ᶠ i in U.f, (m.canvas i).Win (m.R i) (q i) (s i) (m.δ i) (z i)

variable {m} {q : (above g H).Flags A} {z : Base g A}

lemma Bid.sell (h : m.Bid q) : ∃ z, m.Sale q z := by
  have : ∀ᶠ i in U.f, ∃ y, (m.canvas i).Win (m.R i) (q i) (s i) (m.δ i) y :=
    (h.and m.works).mono (fun _ ⟨hr,hw⟩ => hr.board hw.sound hw.sampling)
  obtain ⟨z, hz⟩ := U.eventually_exists.mp this
  exact ⟨z, h, hz⟩

lemma Bid.sized (h : m.Bid q) : s.Sized q :=
  Tame.sized ⟨_, m.radius, Soft.of_inRange (h.mono fun _ hi => hi.range)⟩

namespace Sale

variable (h : m.Sale q z)
include h

lemma activated : s.Activated g m.R z := h.win.mono fun _ hi => hi.activated

lemma sized : s.Sized z := ((h.activated.soft m.sound).tame m.radius).sized

/-- Board estimates. -/
lemma back : Back s H q z where
  norm := by
    apply CostLE.of_sq _ hd_nonneg
    apply CostLE.of_bound ((((limited_ofNat 2000).moderate.mul_negligible m.small).mul_moderate
      m.radius).mul_moderate m.radius)
    ultra [h.win, m.works] with i hi hw
    apply hi.support.norm_sq (hw.nonneg hi.support.range)
    rw [← Beam.flag_zero]
    exact hw.reduction ..
  pairing D ht := by
    obtain ⟨r, hp, hr, G, hg, hc⟩ := ht.obtain_pos
    change s.Close D G at hc
    refine ((hc.play _).hp_right h.bid.sized).trans
      (CostLE.trans ?_ (((hc.symm.play _).hp_right h.sized)))
    apply CostLE.of_bound ((((limited_ofNat 1000).moderate.mul_negligible m.small).mul_moderate
      m.radius).mul_moderate hr)
    ultra [h.win, m.works, hg] with i hi hw hgi
    exact hi.support.static (G i) (hp i) hgi (hw.free _ hgi)
  movement f k := by
    apply CostLE.of_sq
    · apply CostLE.of_bound ((((limited_ofNat 8000).moderate.mul_negligible m.small).mul_moderate
        m.radius).mul_moderate m.radius)
      ultra [h.win, m.works] with i hi hw
      rw [portMotion, portMotion, ← Rack.run_trans, ← Rack.run_trans]
      exact hi.support.dist_sq hi.support _ _ (hw.run _ hi.support.range)
        (hw.run _ hi.support.range) (hw.reduction _)
    · ultra with i
      exact dist_nonneg

/-- Compatibility of two successful sales on a passive extension. -/
lemma passive (D : Fresh g B)
    (hd : ∀ᶠ i in U.f, (D i).InRange (-(m.R i)) (m.R i)) {y : Base g (joint A B)}
    (hy : m.Sale ((above g H).fresh q D) y) :
    s.Close (fun i => (g i).F.board.adjoin (z i) (D i)) y := by
  apply CostLE.negligible _ hd_nonneg
  apply CostLE.of_sq _ le_rfl
  rw [zero_pow (by decide)]
  apply CostLE.of_bound ((((limited_ofNat 12000).moderate.mul_negligible m.small).mul_moderate
    m.radius).mul_moderate m.radius)
  rw [zero_add]
  ultra [h.win, hy.win, hd, m.works] with i hi hyi hdi hw
  exact hi.support.passive hyi.support hdi hw.sound.board_rank
    ((hw.sound.slot_rank _).mpr (box_mass_pos ..)) (fun F hr => hw.free F hr) (hw.run _ hi.support.range)
    (hw.reduction _)

end Sale
end Market

/-- Seed estimate for an exact static input. -/
private lemma seed_estimate {g : Geo} {s : Scale} {H} {c : Canvas g H}
    {R δ : ℝ} {A : Alphabet} {D : g.S.Flag A} {z : g.F.board.Flag A}
    (hw : Works g) (hd : D.InRange (-R) R)
    (h : c.Win R ((g.F.slot (g.box .high H)).play D) s δ z) :
    dist z (g.F.board.play D)^2 ≤ 4000 * δ * R * R := by
  let X := g.F.slot (g.box .high H)
  have hn := h.support.norm_sq (hw.nonneg h.support.range)
    (by rw [← Beam.flag_zero]; exact hw.reduction ..)
  have hp := h.support.static D h.support.pos hd (hw.free D hd)
  have he : dist (g.F.board.play D) 0^2 = dist (X.play D) 0^2 := by
    rw [← pairing_self, ← pairing_self, Score2.pairing_eq, Score2.pairing_eq, Screen.pair_play,
      Screen.pair_play, hw.sound.board_rank,
      show X.rank = 1 from (hw.sound.slot_rank _).mpr (box_mass_pos ..)]
  rw [dist_sq_eq, he]
  rw [← Score2.pairing_eq, pairing_self, ← Score2.pairing_eq] at hp
  linarith only [hn, hp]

lemma Market.seed (m : Market s g H) (D : Fresh g A)
    (hd : ∀ᶠ i in U.f, (D i).InRange (-(m.R i)) (m.R i))
    (hb : m.Bid (fun i => (above g H i).scene.play (D i))) :
    ∃ z, s.Activated g m.R z ∧ s.Close z (fun i => (g i).F.board.play (D i)) := by
  obtain ⟨z, hz⟩ := hb.sell
  refine ⟨z, hz.activated, ?_⟩
  apply CostLE.negligible _ hd_nonneg
  apply CostLE.of_sq _ le_rfl
  rw [zero_pow (by decide)]
  apply CostLE.of_bound ((((limited_ofNat 4000).moderate.mul_negligible m.small).mul_moderate
    m.radius).mul_moderate m.radius)
  rw [zero_add]
  ultra [m.works, hd, hz.win] with i hw hi hwin
  exact seed_estimate hw hi hwin

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

/-!
## Pulse auction

Final sampling theorem for transfer. Data assumed here:

* a sampler-ready panel input q approximating the desired pulse;
* at each low panel a pooled lens comparison with both sides passing
  beam tests, fees stable for low slot;
* calling the pulse in the pool, starting from the low beam, yields
  approximately the push of q from the high beam.

Then sell at panel, use the board estimates and at each low panel use
lens support to compare offerings, hence full transfer.
-/

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

variable {I : Type} {U : UFrame I} {s : Frame U}

section
variable {S : I → Static} {X : ∀ i, Screen (S i)} {A B : I → Alphabet}
    {x : ∀ i, (X i).Flag (A i)} {D : ∀ i, (S i).Flag (B i)}

lemma Frame.Tame.adjoin (hx : s.Tame x) (hd : s.Tame D) :
    s.Tame (fun i => (X i).adjoin (x i) (D i)) := by
  obtain ⟨r, hr, x', hx', hcx⟩ := hx
  obtain ⟨t, ht, D', hd', hcd⟩ := hd
  refine ⟨fun i => r i + t i, ?_, _, ?_, (show s.Close x x' from hcx).adjoin hcd⟩
  · rw [show U.cls (fun i => r i + t i) = U.cls r + U.cls t by ultra with i; rfl]
    exact hr.add ht
  filter_upwards [hx', hd'] with i h₁ h₂
  rw [neg_add]
  exact Screen.adjoin_inRange _ h₁ h₂

end

namespace Proj
open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

variable {g : I → Geo} {A B C : I → Alphabet} {H L : I → Box} {p : Pools g H L}

abbrev View.sent (a : View p) (q : (above g H).Flags A) : a.arena.Flags A :=
  fun i => (p i).left.flag (q i)

abbrev lowFee (g : I → Geo) (L : I → Box) (i) :=
  (g i).F.fee ((g i).box .low (L i))

namespace Market

variable (m : Market s g H)

include m in
lemma close_see {y z : Base g A} (hc : s.Close y z) :
    s.Close (see L y) (see L z) :=
  hc.of_dist_le (m.works.mono (fun _ hw => hw.reduction _ _ _))

include m in
lemma tame_see {y : Base g A} (hy : s.Tame y) : s.Tame (see L y) := by
  obtain ⟨r, hr, z, hz, hc⟩ := hy
  exact ⟨r, hr, see L z, hz.mono (fun _ hi => Beam.flag_inRange _ hi),
    m.close_see (show s.Close y z from hc)⟩

def rate (L : I → Box) (i) :=
  2 * m.R i / ((m.canvas i).μ * ((g i).box .low (L i)).mass)

/-- Usable pool for a low panel, relative to this market. -/
structure Glass (a : View p) : Prop where
  aim : ∀ᶠ i in U.f, (m.canvas i).Aim (m.R i) (m.δ i) (p i)
  factor : Negligible s.M ((U.cls fun i => (p i).factor) - 1)
  high : Contracts s (above g H) a.arena (fun i => (p i).left)
  low : Encounter s (below g L) a.arena (fun i => (p i).right)
  friendly : ∃ η : I → ℝ, Negligible s.M (U.cls (m.rate L) * U.cls η) ∧
    ∀ᶠ i in U.f, Friendly (below g L i) (lowFee g L i) (η i)

namespace Glass

variable {m} {a : View p} (h : m.Glass a)
include h

lemma forward (y : Base g A) (hy : s.Tame y) (D : Fresh g C) (hd : s.Tame D) :
    Better s a.arena (a.arena.fresh (a.start y) D)
      (below g L) ((below g L).fresh (see L y) D) := by
  have e : a.arena.fresh (a.start y) D =
      (fun i => (p i).right.flag ((below g L).fresh (see L y) D i)) :=
    funext fun i => (Beam.flag_adjoin _ _ _).symm
  rw [e]
  exact h.low.better ((m.tame_see hy).adjoin hd)

variable {q : (above g H).Flags A}

/-- Sell to this lens test. -/
lemma sell (hb : m.Bid q) :
    ∃ z, m.Sale q z ∧ Better s (below g L) (see L z) a.arena (a.sent q) := by
  have : ∀ᶠ i in U.f, ∃ z,
      (m.canvas i).Double (m.R i) (q i) (s i) (m.δ i) (p i) z := by
    filter_upwards [m.works, h.aim, hb] with i hw ha hq
    exact hq.both hw.sound hw.sampling ha
  obtain ⟨z, hz⟩ := U.eventually_exists.mp this
  obtain ⟨η, heta, hf⟩ := h.friendly
  refine ⟨z, ⟨hb, hz.mono fun _ hi => hi.toWin⟩, ?_⟩
  refine h.low.of_support hf ?_ (h.high.sized hb.sized) h.factor m.radius heta m.small
  filter_upwards [h.aim, hz] with i ha hi
  exact ⟨hi.lens, (ha.toValid.factor_pos (box_mass_pos ..) (box_mass_pos ..)).le⟩

/-- Return trip for an exact passive extension of sampler input. -/
lemma backward {z : Base g A} (hz : m.Sale q z) (D : Fresh g C)
    (hd : ∀ᶠ i in U.f, (D i).InRange (-(m.R i)) (m.R i))
    (hb : m.Bid ((above g H).fresh q D)) :
    Better s (below g L) ((below g L).fresh (see L z) D)
      a.arena (a.arena.fresh (a.sent q) D) := by
  obtain ⟨y, hy, he⟩ := h.sell hb
  let z' : Base g (joint A C) := fun i => (g i).F.board.adjoin (z i) (D i)
  have c := m.close_see (L := L) (hz.passive D hd hy)
  have e : see L z' = (below g L).fresh (see L z) D :=
    funext fun _ => Beam.flag_adjoin ..
  have e' : a.sent ((above g H).fresh q D) = a.arena.fresh (a.sent q) D :=
    funext fun _ => Beam.flag_adjoin ..
  rw [← e, ← e']
  exact (Better.of_close h.low.left c).trans he

end Glass

/-- Input also ready with a passive extension of the indicated size. -/
structure Lot (r : I → ℝ) (q : (above g H).Flags A) : Prop where
  bid : m.Bid q
  le : U.cls r ≤ U.cls m.R
  fresh {C : I → Alphabet} (D : Fresh g C) :
    (∀ᶠ i in U.f, (D i).InRange (-(r i)) (r i)) → m.Bid ((above g H).fresh q D)

/-- Pulse sampler theorem. -/
theorem auction {S : Set Nat.Primes} {w : Nat.Primes → ℝ} {d : ℝ} {r : I → ℝ}
    {b : Pulses g A B} {y : Base g A}
    (hb : ∀ᶠ i in U.f, 0 ≤ (b i).fraction ∧ (b i).fraction ≤ 1)
    (hy : s.Tame y)
    {q : (above g H).Flags (joint A B)}
    (hlot : m.Lot r q)
    (hc : s.Close q (input H b y))
    (hglass : ∀ L : I → Box, s.Low L →
      ∃ (p : Pools g H L) (a : View p),
        m.Glass a ∧ Alignment s S w d a ∧ s.Close (a.sent q) (a.after b y)) :
    ∃ z, s.Activated g m.R z ∧ s.Transfer S w d r H b y z := by
  obtain ⟨z, hz⟩ := hlot.bid.sell
  refine ⟨z, hz.activated, transfer hb (hz.back.change hc) ?_⟩
  intro L hL
  obtain ⟨p, a, h, ha, hs⟩ := hglass L hL
  refine ⟨p, a, ⟨ha, h.forward y hy, ?_⟩⟩
  intro C D hd
  obtain ⟨E, he, he'⟩ := hd
  change s.Close D E at he'
  have hem : ∀ᶠ i in U.f, (E i).InRange (-(m.R i)) (m.R i) := by
    ultra [he, hlot.le] with i hi hle
    exact ⟨(Score.constant_mono (neg_le_neg hle)).trans hi.1, hi.2.trans (Score.constant_mono hle)⟩
  have h₁ := h.backward hz E hem (hlot.fresh E he)
  exact (Better.of_close h.low.left (Close.rfl.adjoin he')).trans
    (h₁.trans (Better.of_close h.low.right (hs.adjoin he'.symm)))

end Market
end Proj
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
