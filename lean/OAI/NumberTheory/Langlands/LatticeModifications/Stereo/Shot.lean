module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Shooting an ordinary cut into a marked packet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open scoped Ac
open Supply

structure Shot {K : Ac.{0}} [Tensor K] (E : Costumer K) (S : Script) where
  x : Costume E S
  v : x.View
  r : S.Record
  A : Tokens
  X : K

namespace Shot

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} (z : Shot E S)

abbrev wire := z.x.wire
abbrev port := (z.x.a.port z.v).pull z.wire
abbrev eval := (z.x.eye z.v).eval
abbrev coin := E.currency z.r.tray z.A
abbrev src := z.coin ⊗ₒ z.X
abbrev aux := z.wire z.X
abbrev arg := Pkt.atom (deg z.A) z.aux
abbrev gear := z.x.gear z.r
abbrev wheel := z.gear.v (deg z.A)
abbrev load (Y : K) := z.eval (z.wire Y)
abbrev atom := z.aux ⊗ₒ z.wheel
abbrev cell := bipro (fun _ : z.arg.idx => z.atom)
abbrev tgt := z.eval z.cell

def barrel : Mor (z.load z.coin) (z.eval z.wheel) :=
  z.eval.map (z.x.bill z.r z.A)

def launch : Mor (z.wheel ⊗ₒ z.aux) z.cell :=
  (tBraid ..).hom ≫ₐ bipro.incl (fun _ : z.arg.idx => z.atom) ()

def fire : Mor (z.wire z.src) z.cell :=
  (z.wire.mul z.coin z.X).inv ≫ₐ (z.x.bill z.r z.A ▷ₐ z.aux) ≫ₐ z.launch

def feed : Mor (z.load z.src) z.tgt := z.eval.map z.fire

def toss (k : Sb (z.eval z.wheel)) : Sb z.tgt :=
  (z.eval.map z.launch).push ((z.x.a.port z.v).cyl z.aux k)

lemma launch_isIso : z.launch.IsIso := by
  have : Subsingleton z.arg.idx := inferInstanceAs (Subsingleton Unit)
  exact (tBraid ..).hom_isIso.seq
    (bipro.singleton (fun _ : z.arg.idx => z.atom) ()).inv_isIso

lemma feed_pull_toss (k : Sb (z.eval z.wheel)) :
    z.feed.pull (z.toss k) = z.port.cyl z.X (z.barrel.pull k) := by
  rw [feed, fire, toss, z.eval.map_seq, z.eval.map_seq, Mor.seq_pull, Mor.seq_pull,
    (z.eval.map_isIso z.launch_isIso).monic.pull_push]
  rw [port, Porthole.pull_cyl]
  have q : (z.x.a.port z.v).cyl z.aux (z.barrel.pull k) =
      (z.eval.map (z.x.bill z.r z.A ▷ₐ z.aux)).pull ((z.x.a.port z.v).cyl z.aux k) :=
    (z.x.a.port z.v).ten.cyl_pre z.aux (z.x.bill z.r z.A) k
  rw [← q]
  exact ((z.eval.iso (z.wire.mul z.coin z.X)).push_eq_pull _).symm

lemma feed_push_cyl (k : Sb (z.load z.coin)) :
    z.feed.push (z.port.cyl z.X k) = z.toss (z.barrel.push k) := by
  rw [feed, fire, toss, z.eval.map_seq, z.eval.map_seq, Mor.seq_push, Mor.seq_push, port,
    Porthole.pull_cyl]
  have q : (z.x.a.port z.v).cyl z.aux (z.barrel.push k) =
      (z.eval.map (z.x.bill z.r z.A ▷ₐ z.aux)).push ((z.x.a.port z.v).cyl z.aux k) :=
    (z.x.a.port z.v).ten.cyl_map z.aux (z.x.bill z.r z.A) k
  rw [q, ← Mor.seq_push (z.eval.map (z.wire.mul z.coin z.X).hom), ← z.eval.map_seq,
    IsoA.hom_inv, AF.map_aid, Mor.aid_push]

lemma toss_top : z.toss ⊤ = ⊤ := by
  have t : (z.x.a.port z.v).cyl z.aux (⊤ : Sb (z.eval z.wheel)) = ⊤ :=
    (z.x.a.port z.v).ten.cyl_top _
  rw [toss, t, Mor.push_top]
  exact (z.eval.map_isIso z.launch_isIso).epic.range

lemma feed_epic (h : z.barrel.Epic) : z.feed.Epic := by
  rw [Mor.epic_iff_range, ← Mor.push_top]
  have t : z.port.cyl z.X (⊤ : Sb (z.load z.coin)) = ⊤ := z.port.ten.cyl_top _
  rw [← t, z.feed_push_cyl, Mor.push_top, h.range, z.toss_top]

lemma w : z.port.W = 1 := z.x.a.w _

lemma rk_tag {Z} (p : Sb (z.load Z)) :
    Ranked.rk (z.port.tag p) = Ranked.rk p := by
  rw [Porthole.rk_tag, w, div_one, Sb.rk_eq]

lemma mass (h : z.x.Staffed) (Y) : z.port.sys.mass Y = E.rank Y := by
  rw [Porthole.mass_eq, Porthole.rank, w]
  rw [div_one]
  change len _ (z.eval (z.wire Y)) = E.rank Y
  rw [eval, Bench.Eye.len_eval, z.x.a.scale, one_mul, h.rank]

lemma cyl_rk (h : z.x.Staffed) (Y) {Z} (p : Sb (z.load Z)) :
    rk (z.port.cyl Y p) = rk p * E.rank Y := by
  rw [← z.rk_tag, ← z.rk_tag p, ← z.mass h Y]
  exact z.port.sys.rk_cyl _ (z.port.tag p)

lemma cyl_inf (Y) {Z} (p q : Sb (z.load Z)) :
    z.port.cyl Y (p ⊓ q) = z.port.cyl Y p ⊓ z.port.cyl Y q :=
  z.port.ten.cyl_inf Y (z.port.tag p) (z.port.tag q)

lemma cyl_top (Y Z) : z.port.cyl Y (⊤ : Sb (z.load Z)) = ⊤ := z.port.ten.cyl_top Y

lemma cyl_gap (h : z.x.Staffed) (Y) {Z} (p q : Sb (z.load Z)) :
    gap (z.port.cyl Y p) (z.port.cyl Y q) = gap p q * E.rank Y := by
  rw [gap, gap, ← z.cyl_inf, z.cyl_rk h, z.cyl_rk h, sub_mul]

end Shot

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
