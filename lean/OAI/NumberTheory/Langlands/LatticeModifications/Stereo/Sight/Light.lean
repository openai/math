module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Shot
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Light from a sigil cut through a marked packet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open scoped Ac
open Supply

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S}

/-- An arithmetic shot. -/
structure Sight (_s : g.Shop) (W : WireSys B.N) where
  x : Tailor W
  v : x.a.View
  r : (B.script S W).Record
  A : Tokens
  X : B.N.op

namespace Sight

variable {s : g.Shop} {W : WireSys B.N} (z : Sight s W)

abbrev shot : Shot g.costumer (B.script S W) := ⟨z.x.actor s, z.v, z.r, z.A, z.X⟩

abbrev base := z.r.tray.base z.A
abbrev w := z.base.withZoom z.r.tray.badgeZoom
abbrev cut := B.Cuts S W z.w
abbrev sigil := ((B.lib S).v z.w).op
abbrev eye := Sb (z.shot.load z.sigil)
abbrev ray := Sb z.shot.tgt

def «seal» (p : z.cut) : z.eye := (z.x.special z.v).sp (W.toOp _ p)

def faint (p : z.eye) : Sb (z.shot.load z.shot.coin) :=
  z.shot.port.cyl (g.ribbon.v z.w) p

def glare (p : z.eye) : Sb (z.shot.load z.shot.src) :=
  z.shot.port.cyl z.X (z.faint p)

def light (p : z.eye) : z.ray := z.shot.feed.push (z.glare p)

def speak (p : z.cut) : z.ray := z.light (z.seal p)

def factor : ℝ := (B.fuel S).ribbon z.w * g.rank z.X

structure On : Prop where
  ready : g.Ready
  staffed : z.shot.x.Staffed

theorem light_eq (p : z.eye) : z.light p = z.shot.toss (z.shot.barrel.push (z.faint p)) :=
  z.shot.feed_push_cyl (z.faint p)

theorem faint_top : z.faint ⊤ = ⊤ := z.shot.cyl_top (g.ribbon.v z.w) z.sigil

theorem faint_inf (p q : z.eye) : z.faint (p ⊓ q) = z.faint p ⊓ z.faint q :=
  z.shot.cyl_inf (g.ribbon.v z.w) (Z := z.sigil) p q

theorem glare_top : z.glare ⊤ = ⊤ := by rw [glare, faint_top, z.shot.cyl_top]

theorem glare_inf (p q : z.eye) : z.glare (p ⊓ q) = z.glare p ⊓ z.glare q := by
  unfold glare
  rw [faint_inf, z.shot.cyl_inf]

theorem seal_badge (p : z.cut) :
    z.shot.port.tag (z.faint (z.seal p)) =
      (z.x.special z.v).sp (W.op.ten.cyl _ (W.toOp _ p)) :=
  ((z.x.special z.v).sp_cyl (g.ribbon.v z.w) (W.toOp _ p)).symm

theorem ker_inlet (h : z.x.Key s) (a : z.r.Sound) (b : z.base ⊆ z.r.tray.badges) :
    z.faint (z.seal (z.r.plan z.w)) =
      (z.shot.eval.map ((z.shot.x.chart z.r).π z.base)).ker :=
  Eq.trans (z.seal_badge _) (h.ker z.v z.r z.base a b).symm

theorem seal_glare (p : z.cut) :
    z.shot.port.tag (z.glare (z.seal p)) =
      (z.x.special z.v).sp (W.op.ten.cyl _ (W.op.ten.cyl (g.ribbon.v z.w) (W.toOp _ p))) := by
  rw [(z.x.special z.v).sp_cyl, (z.x.special z.v).sp_cyl]
  rfl

lemma seal_rank (p : z.cut) :
    rk (z.seal p) = W.mass ((B.lib S).v z.w) - rk p := by
  rw [← z.shot.rk_tag]
  exact (z.x.special z.v).rk_sp (W.toOp _ p)

lemma seal_bot : z.seal ⊥ = ⊤ :=
  (z.x.special z.v).sp_top

lemma seal_price (p : z.cut) : gap ⊤ (z.seal p) = rk p := by
  rw [gap, top_inf_eq, ← z.seal_bot, seal_rank, seal_rank]
  simp

lemma seal_anti : Antitone z.seal := by
  intro p q h
  exact SpMap.mono (S := W.op.toPP)
    (T := z.shot.port.sys.toPP) (z.x.special z.v).toSpMap
    ((W.toOp_le q p).mpr h)

lemma seal_gap (p q : z.cut) : gap (z.seal p) (z.seal q) ≤ gap q p := by
  calc
    _ ≤ rk (z.seal p) - rk (z.seal (q ⊔ p)) :=
      sub_le_sub_left (rk_mono (le_inf (z.seal_anti le_sup_right) (z.seal_anti le_sup_left))) _
    _ = _ := by rw [seal_rank, seal_rank, sub_sub_sub_cancel_left, gap_eq]

namespace On

variable {z} (h : z.On)

include h

lemma nonneg : 0 ≤ z.factor := by
  refine mul_nonneg ((B.fuel S).ribbon_pos _).le ?_
  change 0 ≤ g.costumer.rank z.X
  rw [← z.shot.mass h.staffed]
  exact z.shot.port.sys.mass_nonneg z.X

lemma faint_gap (p q : z.eye) :
    gap (z.faint p) (z.faint q) = gap p q * (B.fuel S).ribbon z.w := by
  rw [← h.ready.calibration]
  exact z.shot.cyl_gap h.staffed (g.ribbon.v z.w) (Z := z.sigil) p q

lemma glare_gap (p q : z.eye) :
    gap (z.glare p) (z.glare q) = gap p q * z.factor := by
  rw [glare, glare, z.shot.cyl_gap h.staffed, h.faint_gap, mul_assoc]; rfl

lemma light_gap (p q : z.eye) :
    gap (z.light p) (z.light q) ≤ gap p q * z.factor :=
  (z.shot.feed.gap_push _ _).trans_eq (h.glare_gap p q)

lemma speak_gap (p q : z.cut) :
    gap (z.speak p) (z.speak q) ≤ gap q p * z.factor :=
  (h.light_gap ..).trans (mul_le_mul_of_nonneg_right (z.seal_gap ..) h.nonneg)

lemma speak_rdist (p q : z.cut) :
    rdist (z.speak p) (z.speak q) ≤ rdist p q * z.factor := by
  rw [rdist_comm p, rdist, rdist, add_mul]
  exact add_le_add (h.speak_gap p q) (h.speak_gap q p)

lemma toss_gap (k : Sb (z.shot.eval z.shot.wheel)) (p : z.eye) :
    gap (z.shot.feed.pull (z.shot.toss k)) (z.glare p) =
      gap (z.shot.barrel.pull k) (z.faint p) * g.rank z.X := by
  rw [Shot.feed_pull_toss]
  exact z.shot.cyl_gap h.staffed z.X ..

end On

end Sight

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
