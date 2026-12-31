module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Atlas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PanelCharges
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Pulse accounts

Whenever an addition is passed through a beam, we track a d₁ charge
alongside fee in the same account. This single account certifies both
readiness on the high panel and approximate commutation with the pooled
lenses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

open _root_.Filter

section

variable {S : Static} {X Y : Screen S} {A : Alphabet}

/-- Pay plus charge for offering y in place of the push. -/
def price (f : Fee X) (b : Beam X Y) (m : ℝ) (x : X.Flag A) (y : Y.Flag A) : EReal :=
  f.pay x + ↑(m * (b.flag x).d1 y : ℝ)

/-- The addition defect is covered; here we use exact push in the
second operand. -/
structure Ledger (f : Fee X) (b : Beam X Y) (m : ℝ) : Prop where
  exact_price {A : Alphabet} (x : X.Flag A) : price f b m x (b.flag x) = f.pay x
  add {A : Alphabet} (x z : X.Flag A) (y : Y.Flag A) : x.Bounded → z.Bounded →
    price f b m (x + z) (y + b.flag z) ≤ price f b m x y + f.pay z

lemma ledger_free (hsub : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PayAdd) (f : Fee X) (b : Beam X Y) : Ledger f b 0 where
  exact_price _ := by simp [price]
  add _ _ _ hx hz := by simpa [price] using hsub f hx hz

end

/-- Surface fee and metric bounds used for the charge argument. -/
structure Books : Prop where
  sub : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PayAdd
  ledger {g : Geo} {H L} {p : PanelPool g H L} :
    g.F.Sound → Globe p → (upper g H).Regular →
    Ledger (g.F.fee _) p.left (p.total / 2)
  d1 {X : Rack} {A : Alphabet} {x y : X.Flag A} {M : ℝ} : 0 ≤ M →
    x.InRange (-M) M → y.InRange (-M) M → dist x y ^ 2 ≤ 2*M * x.d1 y

section

variable {S : Static} {X Y : Screen S} {A B : Alphabet}
    {f : Fee X} {b : Beam X Y} {m r c : ℝ}

lemma pay_adjoin (hsub : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PayAdd) (f : Fee X)
    {x : X.Flag A} {D : S.Flag B} (hx : x.Bounded) (hd : D.InRange (-r) r)
    (hp : f.pay x ≤ c) :
    f.pay (X.adjoin x D) ≤ ↑(c + r * f.total) := by
  simpa [Fee.toll] using _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.toll_adjoin hsub f hd hx hp 0

namespace Ledger

variable (h : Ledger f b m)
include h

/-- Range certificate and fee bound. -/
structure Entry (_h : Ledger f b m) (r c : ℝ) (x : X.Flag A) (y : Y.Flag A) : Prop where
  range : x.InRange (-r) r
  range' : y.InRange (-r) r
  bound : price f b m x y ≤ c

lemma add_static {x : X.Flag A} {y : Y.Flag A} {R}
    (hx : h.Entry R c x y) {v : S.Flag A} (hv : v.InRange (-r) r) :
    h.Entry (R+r) (c + r*f.total) (x + X.play v) (y + Y.play v) where
  range := by rw [neg_add]; exact inRange_add hx.range (X.play_inRange hv)
  range' := by rw [neg_add]; exact inRange_add hx.range' (Y.play_inRange hv)
  bound := by
    rw [EReal.coe_add, ← b.flag_play]
    exact (h.add _ _ _ ⟨_, _, hx.range⟩ ⟨_, _, X.play_inRange hv⟩).trans
      (add_le_add hx.bound (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.play _ hv))

lemma interpolate {x z : X.Flag A} {t : ℝ} (hx : x.InRange (-r) r) (hz : z.InRange (-r) r)
    (px : f.pay x ≤ c) (pz : f.pay z ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    h.Entry r c (interp x z t) (interp (b.flag x) (b.flag z) t) := by
  rw [Score2.interp_eq _ _ ht ht', Score2.interp_eq _ _ ht ht', ← b.flag_scale,
    ← b.flag_scale]
  have hr := inRange_scale hx (sub_nonneg.mpr ht')
  have hs := inRange_scale hz ht
  have e (u : ℝ) : (1-t)*u + t*u = u := by ring
  refine ⟨by simpa only [e] using inRange_add hr hs, ?_, ?_⟩
  · simpa only [e] using inRange_add (b.flag_inRange hr) (b.flag_inRange hs)
  · apply (h.add _ _ _ ⟨_, _, hr⟩ ⟨_, _, hs⟩).trans
    rw [h.exact_price, f.pay_scale _ (sub_nonneg.mpr ht'), f.pay_scale _ ht]
    calc
      _ ≤ ((1-t : ℝ) : EReal) * ↑c + ↑t * ↑c := add_le_add
        (mul_le_mul_of_nonneg_left px (EReal.coe_nonneg.mpr (sub_nonneg.mpr ht')))
        (mul_le_mul_of_nonneg_left pz (EReal.coe_nonneg.mpr ht))
      _ = _ := by rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, e]

end Ledger
end

variable {s : Scale} {g : Geo} {H L : Box} {G r R M : ℝ} {A B : Alphabet}

/-- Pulse with input ranges exact. -/
structure Capped (r : ℝ) (u : Pulse g A B) : Prop where
  lo : 0 ≤ u.fraction
  hi : u.fraction ≤ 1
  fresh : u.fresh.InRange (-r) r
  v₁ : u.v₁.InRange (-r) r
  v₂ : u.v₂.InRange (-r) r
  v₃ : u.v₃.InRange (-r) r

/-- Pulse on the arena. -/
def Arena.fire (a : Arena g) (u : Pulse g A B) (x : a.Flag A) :=
  let k := a.scene.adjoin x u.fresh
  u.finish a.scene.toScreen k (a.act u.gate k)

section

variable {a z : Arena g} {x : a.Flag A} {u : Pulse g A B} {f : Fee a.scene.toScreen}
    {b : Beam a.scene.toScreen z.scene.toScreen} {m c η : ℝ}

/-- Ledger entry after the pulse. -/
lemma Ledger.pulse (h : Ledger f b m) (hsub : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PayAdd)
    (ha : a.scene.Sound) (hf : Friendly a f η) (hb : Respects a z b)
    (hu : Capped r u) (hr : 0 < R+r) (he : 0 ≤ η)
    (hx : x.InRange (-R) R) (hp : f.pay x ≤ c) :
    h.Entry (R+4*r) (c + 4*r*f.total + η*(R+r))
      (a.fire u x) (z.fire u (b.flag x)) := by
  let k := a.scene.adjoin x u.fresh
  have hk : k.InRange (-(R+r)) (R+r) := by
    rw [neg_add]
    exact Screen.adjoin_inRange _ hx hu.fresh
  have pk := pay_adjoin hsub f ⟨_, _, hx⟩ hu.fresh hp
  have pg : f.pay (a.act u.gate k) ≤ ↑(c+r*f.total + η*(R+r)) := by
    rw [EReal.coe_add]
    exact (hf.pay_act _ _ _ hr hk).trans (add_le_add pk le_rfl)
  have e := h.interpolate hk (ha.act_inRange _ hk)
    (pk.trans (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (mul_nonneg he hr.le))))
    pg hu.lo hu.hi
  rw [hb.act] at e
  dsimp [k] at e
  rw [Beam.flag_adjoin] at e
  rw [show R+4*r = R+r+r+r+r by ring, show c + 4*r*f.total + η*(R+r) =
    c+r*f.total + η*(R+r) + r*f.total + r*f.total + r*f.total by ring]
  exact h.add_static (h.add_static (h.add_static e hu.v₁) hu.v₂) hu.v₃

end

abbrev abovePanel (g : Geo) (H) := Arena.slot g (upper g H)

variable {u : Pulse g A B} {x : (abovePanel g H).Flag A}
    {y : g.F.board.Flag A}

namespace Dial

variable (h : Dial s g H G r R M) (hb : Books) (hf : g.F.Sound)
    (hu : Capped r u) (hx : Load s G R y x)
include h hb hf hu hx

lemma entry {a : Arena g} {b : Beam (g.F.slot (upper g H)) a.scene.toScreen} {m}
    (hl : Ledger (g.F.fee _) b m) (hr : Respects (abovePanel g H) a b) :
    hl.Entry (R+4*r) (2*M * ((M-20*G)*H.moment))
      ((abovePanel g H).fire u x) (a.fire u (b.flag x)) := by
  have := h.g0
  have := H.moment_pos
  have := h.pos
  have := h.base
  have := h.mpos
  have e := hl.pulse hb.sub (g.scene_sound hf.toSlotLaw _)
    (h.high_account.friendly hf) hr hu (by positivity) (by positivity)
    hx.range hx.pay
  refine ⟨e.range, e.range', e.bound.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  have hv := h.high_account.total hf
  have hm : R+r ≤ M := by linarith [h.buffer]
  calc
    _ ≤ 2*M * ((R+5*G)*H.moment) + 4*M * (G*H.moment) + 5*(G*H.moment)*M := by
      have := h.large_R
      have := h.large_r
      have := (g.F.fee (upper g H)).total_nonneg
      gcongr
    _ = 2*M * ((R+5*G+9*G/2)*H.moment) := by ring
    _ ≤ _ := by gcongr; linarith [h.buffer]

lemma fire_ready {c : Canvas g H} (hc : c.Fit s (δ s)) :
    let q := (abovePanel g H).fire u x
    c.Ready M q s (δ s) ∧
      ∀ {C} (v : g.S.Flag C), v.InRange (-r) r →
        c.Ready M ((abovePanel g H).scene.adjoin q v) s (δ s) := by
  intro q
  have e := h.entry hb hf hu hx (a := abovePanel g H) (ledger_free hb.sub _ (.id _))
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hq := e.range
  have hp := e.bound
  simp only [price, zero_mul, EReal.coe_zero, add_zero] at hp
  have := h.pos
  have := h.mpos
  have := h.g0
  have := H.moment_pos
  have hw : R+4*r+r ≤ M := by linarith [h.buffer]
  constructor
  · apply h.ready hf hc (Score.InRange.mono hq (by linarith) (by linarith))
    apply hp.trans
    rw [EReal.coe_le_coe_iff]
    gcongr
    linarith
  · intro C v hv
    apply h.ready hf hc (Score.InRange.mono (Screen.adjoin_inRange _ hq hv) (by linarith) hw)
    apply (pay_adjoin hb.sub _ ⟨_, _, hq⟩ hv hp).trans
    rw [EReal.coe_le_coe_iff]
    have hf' : r * (g.F.fee (upper g H)).total ≤ M * (G*H.moment) :=
      mul_le_mul h.large_r (h.high_account.total hf) (Fee.total_nonneg _) h.mpos.le
    linarith [show 0 ≤ M * (G*H.moment) by positivity]

lemma commute (hl : s.Low L)
    {p : PanelPool g H L} (hp : Globe p) {P} {v : Facets p} (ha : Atlas P v) :
    dist (p.left.flag ((abovePanel g H).fire u x)) (v.top.fire u (p.left.flag x)) ^ 2 ≤ δ s ^ 4 := by
  have e := h.entry hb hf hu hx (hb.ledger hf hp h.high_account.reg) ha.high
  let q := (abovePanel g H).fire u x
  let z := v.top.fire u (p.left.flag x)
  let D := (p.left.flag q).d1 z
  have := h.g0
  have := h.mpos
  have := H.moment_pos
  have hw : R+4*r ≤ M := by linarith [h.buffer, h.pos]
  have hq : q.InRange (-M) M := Score.InRange.mono e.range (neg_le_neg hw) hw
  have hm : p.total/2 * D ≤ 2*M * ((M-20*G)*H.moment) + M * (g.F.fee (upper g H)).total := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add]
    calc
      _ ≤ ↑(p.total/2 * D) + (g.F.fee (upper g H)).toll M q :=
        le_add_of_nonneg_right (Fee.toll_nonneg _ hq)
      _ ≤ _ := by
        rw [Fee.toll, ← add_assoc, add_comm _ ((g.F.fee _).pay _)]
        exact add_le_add e.bound le_rfl
  have hd : p.total * D ≤ 4 * M^2 * H.moment := by
    linarith [mul_le_mul_of_nonneg_left (h.high_account.total hf) h.mpos.le,
      show 0 ≤ M * (G * H.moment) by positivity]
  apply (hb.d1 h.mpos.le (p.left.flag_inRange hq)
    (Score.InRange.mono e.range' (neg_le_neg hw) hw)).trans
  change 2*M * D ≤ _
  apply le_of_mul_le_mul_left _ hp.pos
  linarith [mul_le_mul_of_nonneg_left hd h.mpos.le,
    mul_le_mul_of_nonneg_left (h.low_slack hl) H.moment_pos.le,
    mul_le_mul_of_nonneg_right hp.area (show 0 ≤ δ s ^ 4 by positivity),
    show 0 ≤ M^3 * H.moment by positivity]

end Dial

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
