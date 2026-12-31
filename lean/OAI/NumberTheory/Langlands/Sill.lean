module

public import OAI.NumberTheory.Langlands.Mist
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Mooring
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! Coefficient spend through a cameo, seen upstairs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {B : Bench} {G : Type} [AddCommGroup G]
variable {R S : Graded B.N G} (c : Coat R) (s : Socket B)
variable {u h v : G}

abbrev wax (d : Car R B.A h (tUnit _) (tUnit _)) : Coin B (R.v h) :=
  d.arr ≫ₐ B.F.map (tLUnit _).hom

private lemma through_π (π : R.Hom S) (e : u+h=v)
    (d : Car R B.A h (tUnit _) (tUnit _)) :
    s.eye.map (spend (R.mul e) (wax d)) ≫ₐ s.eye.eval.map (π.app v) =
      s.eye.eval.map (π.app u) ≫ₐ
        s.eye.map (spend (S.mul e) (wax (d.push π))) := by
  have t : wax (d.push π) = wax d ≫ₐ B.F.map (π.app h) := by
    change (_ ≫ₐ _) ≫ₐ _ = (_ ≫ₐ _) ≫ₐ _
    rw [Mor.seq_assoc,Mor.seq_assoc,← AF.map_seq,← AF.map_seq,tLUnit_nat]
  rw [← s.eye.map_passive,← s.eye.map_passive,← s.eye.map_seq,← s.eye.map_seq,
    t, spend_eq,spend_eq,pocket_seq _ (wax d),Active.wl_passive,Mor.seq_assoc,Mor.seq_assoc,
    ← raₐ% pocket_natural]
  simp only [← AF.map_seq]
  rw [π.mul,raₐ% wr_seq_wl]

lemma spend_hi (e : u+h=v)
    {d : Car R B.A h (tUnit _) (tUnit _)}
    {f : Car c.B B.A h (tUnit _) (tUnit _)} (r : c.Rep d f) :
    (s.eye.map (spend (c.B.mul e) (wax f))).push (c.crown s u).hi ≤
      (c.crown s v).hi := by
  rw [Sq.hi,Sq.hi,Coat.crown,Coat.crown,c.cameo_pull,c.cameo_pull,← Mor.push_le_iff,
    ← Mor.seq_push,through_π, Mor.seq_push,(c.cameo_epi _ _).push_pull,← Mor.seq_push]
  unfold Coat.Rep at r
  rw [← r, ← through_π,Mor.seq_push]
  exact Mor.push_mono _ le_top
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open scoped Ac _root_.Topology
open LatticeModifications Coat Cloud PIT Filter

variable [Wires.ExtensionKit.{0,0}]

namespace Fleet
variable (q : Fleet) (w : Height) {u h v : Grade}

abbrev Slip (h : Grade) :=
  Car q.CD.B q.D.B.A h (tUnit _) (tUnit _)

abbrev Mark (h : Grade) := Mor (q.ev w (tUnit _)) (q.Plain w h)

def spritz (f : q.Slip h) : q.Mark w h := q.sp w (wax f)

def jet (e : u+h=v) (c : q.Mark w h) : Mor (q.Plain w u) (q.Plain w v) :=
  let p := q.E.eye w
  p.eval.map (tRUnit _).inv ≫ₐ p.active.wl _ c ≫ₐ p.eval.map (q.R.mul e)

lemma spritzes {f : q.Slip h} (ok : (q.medium w).ok f.arr) :
    q.SeesD w (wax f) (q.spritz w f) :=
  ⟨((q.seesD w ok).seq ((q.link_lunit (q.coeff h)).hom.seesD w)).ok,rfl⟩

lemma jet_high (e : u+h=v) {f : q.Slip h} {d}
    (rep : q.CD.Rep d f) (ok : (q.medium w).ok f.arr) :
    (q.jet w e (q.spritz w f)).push (q.rootHiD w u) ≤ q.rootHiD w v := by
  have t : q.SeesD w (spend (q.CD.B.mul e) (wax f)) (q.jet w e (q.spritz w f)) :=
    ((q.link_runit (q.coeff u)).inv.seesD w).seq
      (((q.spritzes w ok).wl (q.coeff u)).seq ((q.link_mul e).seesD w))
  exact t.follows.inc (spend_hi _ (q.D.socket w) _ rep)

lemma silent_high (v) : (q.E.socket w).Silent (q.rootHiD w v) := by
  apply Socket.silent_supported
  apply q.wash_supports w (p := (q.cameoD w v).hi)
  erw [Sq.hi,Coat.cameo_pull]
  exact Gyro.ceiling_free (q.D.socket w) q.CD v

lemma silent_low (v) : (q.E.socket w).Silent (q.rootLoD w v) :=
  Socket.silent_supported _ (q.rootLoD_supported w v)

lemma jet_spend (e : u+h=v) (c : Coin q.E.B (q.R.v h)) :
    (q.E.eye w).map (spend (q.R.mul e) c) = q.jet w e ((q.E.eye w).map c) := by
  simp only [spend,Bench.Eye.map_seq,Bench.Eye.map_passive,Bench.Eye.map_wl]
  rfl

def blot (τ : q.Watch w) (e : u+h=v) (f : q.Slip h) :=
  gap (q.rootHiD w v) ((q.jet w e (q.spritz w f)).push (q.rootHiD w u) ⊔
    (q.E.socket w).night τ (q.rootHiD w v) (q.rootLoD w v))

lemma blot_gloom {R F : q.N} {τ : q.Watch w} (k : (q.E.socket w).Whisk τ)
    (e : u+h=v) {f : q.Slip h} {d}
    (rep : q.CD.Rep d f) (ok : (q.medium w).ok f.arr)
    {g : q.Cannon h R F} {c : Coin q.E.B (q.R.v h)}
    (r : Exposes c g) (t : (q.E.eye w).map c = q.spritz w f) :
    q.blot w τ e f = q.gloom w τ e g := by
  have p := q.jet_high w e rep ok
  unfold blot
  erw [← t, ← q.jet_spend w e c] at p ⊢
  exact (q.E.socket w).slack_bills _ r (q.silent_high w u)
    (Socket.Silent.sup _ (q.silent_low w v)
      (Socket.silent_clock _ k (q.silent_high w v))) p

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
