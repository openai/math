module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Booklet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holder
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.TesterBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency

/-!
# One-year crest: from badge-panel votes to coupon sight

Using the same fiscal gear and stamp as in `snow`, compare candidate
missed loss after actual specializing, at fixed width and any auxiliary.
This module's year comparison accepts bare reductions along *any*
sound shade. Not yet tying the stamp to the actual sight.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

/-!
## Repricing through a shade

A gear reading, a width reading and their two activations: the capturing
gap of the width reading can already be bounded in the gear, up to cutting
away depth. This uses pullback along an epi; enlarge the source by
its depth, and similarly the target.

-/

section

open PIT
open scoped Ac

variable {B : Bench} {p q : Lamp B} {s : p.Shade q}
  {h : Holder p} {X Y : B.N}

@[expose] section
structure Glint (s : p.Shade q) (h : Holder p) : Prop where
  sound : s.Sound
  valid : h.Valid
  sal {X : B.N} (C : h.c.Cut X) : h.sal C
  tau : h.alpha h.width = p.τ
end

private lemma range_rep (a : s.Sound) (U : p.Cut X) :
    ∃ f : B.Arr X X, (p.eye.map f).range = U := by
  obtain ⟨g,eq⟩ := a.wide.rich.columns U U.incl
  obtain ⟨f,k⟩ := a.wide.rich.onto (g ≫ₐ U.incl)
  have e : (p.eye.map f).range = U := by rw [k,eq]; simp
  exact ⟨_,e⟩

lemma shade_irrel {t : p.Shade q} (a : s.Sound) (b : t.Sound)
    {U : p.Cut X} {u : q.Cut X} (r : s.Reduces U u) :
    t.Reduces U u := by
  obtain ⟨f,e⟩ := range_rep a U
  simpa only [e, r.cover a f e] using b.reduces_range f

lemma exists_red (a : s.Sound) (U : p.Cut X) : ∃ u, s.Reduces U u := by
  obtain ⟨f,e⟩ := range_rep a U
  exact ⟨_, e ▸ a.reduces_range f⟩

variable (g : Glint s h)
include g

private lemma showGap (C C' : h.c.Cut X) :
    p.factor * gap (h.showCut C) (h.showCut C') = gap C C' / h.width := by
  rw [gap, gap, ← g.valid.inf (g.sal _) (g.sal _), mul_sub, sub_div]
  exact congrArg₂ (· - ·) (g.valid.length (g.sal C)) (g.valid.length (g.sal _))

private lemma shadeGap (c c' : q.Cut X) :
    p.factor * gap (s.incl.sub c) (s.incl.sub c') = q.factor * gap c c' := by
  have k (u : q.Cut X) : p.factor * rk (s.incl.sub u) = q.factor * rk u := by
    change p.factor * (len p.C).rk (s.incl.map u.incl) = _
    rw [(len p.C).rk_monic (g.sound.exact.map_monic u.incl_monic), g.sound.length]
    rfl
  rw [gap, gap, ← g.sound.exact.sub_inf, mul_sub, mul_sub, k, k]

variable {C : h.c.Cut X} {c : q.Cut X}

private lemma tails (r : s.Reduces (h.showCut C) c) :
    s.Matches (h.showCut (C ⊔ Depths.D h.width _)) c := by
  have e : Depths.D h.width (h.c.ev X) = (tau h.width _).push ⊤ := by
    rw [Mor.push_top, tau_range]
  rw [g.valid.sup (g.sal _) (g.sal _), e, g.valid.push _ (g.sal _), g.tau, g.valid.top,
    Mor.push_top]
  have a := r.sup g.sound ((g.sound.matches_deep X).reduces g.sound)
  rw [sup_bot_eq] at a
  exact a.matches_of_deep_le g.sound le_sup_right

lemma Glint.through (r : s.Reduces (h.showCut C) c) {E : h.c.Cut Y} {e : q.Cut Y}
    (a : s.Reduces (h.showCut E) e)
    {f : Mor X Y} (epi : (h.c.ev.map f).Epic) :
    q.factor * gap ((q.eval.map f).pull e) c ≤
      gap (h.c.comap f E) (C ⊔ Depths.D h.width _) / h.width := by
  have eq : h.c.comap f (E ⊔ Depths.D h.width _) =
      h.c.comap f E ⊔ Depths.D h.width _ := by
    change Mor.pull _ _ = _
    rw [sup_comm E, ← Depths.push_D _ epi, Mor.pull_sup_push, sup_comm]
    rfl
  have t := ((tails g a).pull_p g.sound f)
  rw [← g.valid.comap f (g.sal _), eq] at t
  rw [← shadeGap g, ← (tails g r).reduces g.sound, ← t.reduces g.sound]
  refine (mul_le_mul_of_nonneg_left ((s.reduce X).gap_push ..) p.pos.le).trans_eq ?_
  rw [showGap g, gap_eq, gap_eq]
  rw [sup_assoc, sup_eq_right.mpr le_sup_right]

end

/-! ## Year repricing -/

open Stereo PIT Custodian Supply Mirror
open scoped Ac

private lemma reseat_comap {g : Gear} {X Y Z : g.N} {f : Mor X Y} {t : Mor X Z}
    (e : ArrowEq f t) (C : g.c.Cut Z) :
    g.c.comap f (reseat (g := g) Y C) = g.c.comap t C := by
  cases e
  simp [reseat]

@[expose] section

section

variable {K : Ac.{0}} [Tensor K] {D : Costumer K} {S : Script}
variable (z : Shot D S)

abbrev chart := (z.x.chart z.r)
abbrev slotword := z.r.tray.base z.A
variable {z} {p : Lamp z.x.B} {h : Holder p}
  {s : p.Shade (z.x.lamp z.v)}

abbrev Smear (z : Shot D S) {p : Lamp z.x.B} (h : Holder p) :=
  ∀ α, h.c.Cut ((chart z).book.v α)

/-- A panel on paid tokens from a sticker price. -/
abbrev feesight (E : Smear z h) : h.c.Cut z.wheel :=
  reseat (g := h.gear) z.wheel (E z.A.pay)

/-- Fiscal failure cost, not yet multiplied by auxiliary-wire rank. -/
abbrev fog (E : Smear z h) (C : h.c.Cut (z.wire z.coin)) : ℝ :=
  gap (h.c.comap ((chart z).π (slotword z)) (E (slotword z))) (C ⊔ Depths.D h.width _)
    / h.width

structure SafeShot (z : Shot D S) : Prop where
  ready : z.x.Ready
  snd : z.r.Sound
  tokens : z.A ⊆ z.r.tray.kit.tokens
  plain : z.A.Plain

lemma barrel_miss [Dust.ChartKit] (hz : SafeShot z)
    (g : Glint s h)
    {C : h.c.Cut (z.wire z.coin)} {c : Sb (z.load z.coin)}
    (red : s.Reduces (h.showCut C) c)
    (E : Smear z h) {e : Sb (z.eval z.wheel)}
    (read : s.Reduces (h.showCut (feesight E)) e) :
    gap (z.barrel.pull e) c ≤ fog E C := by
  have epi : (h.c.ev.map (z.x.bill z.r z.A)).Epic := by
    obtain ⟨r,q⟩ := hz.ready.bill_split hz.snd hz.tokens hz.plain
    refine Mor.Epic.of_seq (f := h.c.ev.map r) ?_
    rw [← h.c.ev.map_seq,q,h.c.ev.map_aid]
    exact (Mor.IsIso.aid _).epic
  have eq : h.c.comap (z.x.bill z.r z.A) (feesight E) =
      h.c.comap ((chart z).π (slotword z)) (E (slotword z)) := by
    unfold feesight
    rw [← hz.plain.base z.r.tray]
    exact reseat_comap (g := h.gear) (hz.ready.bill_arrowEq hz.snd hz.tokens hz.plain) _
  have q := g.through red read epi
  rw [eq, show (z.x.lamp z.v).factor = 1 from rfl, one_mul] at q
  exact q

end

section

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {σ : g.Shop}
variable {W : WireSys B.N} {z : Sight σ W}
variable {p : Lamp z.shot.x.B} {h : Holder p}
  {s : p.Shade (z.shot.x.lamp z.shot.v)}

/-- Charge through a reduced receipt. -/
lemma sun [Dust.ChartKit] (on : z.On) (safe : SafeShot z.shot)
    (gl : Glint s h)
    {C : h.c.Cut (z.shot.wire z.shot.coin)} {d : z.cut}
    (red : s.Reduces (h.showCut C) (z.faint (z.seal d)))
    (E : Smear z.shot h) {e}
    (read : s.Reduces (h.showCut (feesight E)) e) :
    gap (z.shot.feed.pull (z.shot.toss e)) (z.glare (z.seal d)) ≤
      fog E C * g.rank z.X := by
  rw [on.toss_gap]
  exact mul_le_mul_of_nonneg_right (barrel_miss safe gl red E read)
    ((mul_nonneg_iff_of_pos_left ((B.fuel S).ribbon_pos z.w)).mp on.nonneg)

end

end

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
