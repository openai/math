module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CinemaAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Showing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WinWeave
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Transporting a print to another width
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections OrderDual
open scoped Ac

variable {R : Arith} {A B : Alphabet}

namespace Seat

variable {K : Sky} {S : Static} (k : Seat R K) (M : MountOp S R)
variable (p : Nat.Primes) (a b : ℝ)

def winGate (w : ℝ) (f : A.Gate B)
    (x : k.Acut (M.r.tile A) w p a b) : k.Acut (M.r.tile B) w p a b :=
  toDual (((k.P.reduce p a b).map ((k.t.T w).obj ◁ₐ (M.r.iso f).hom)).push x.ofDual)

theorem winGate_eq (w) (f : A.Gate B) (x) :
    k.winGate M p a b w f x =
      toDual (((k.P.reduce p a b).map ((k.t.T w).obj ◁ₐ (M.r.iso f).inv)).pull x.ofDual) :=
  congrArg toDual (((k.P.reduce p a b).iso (M.r.relay (k.t.T w) f)).push_eq_pull _)

set_option backward.isDefEq.respectTransparency.types false in
theorem rad_winGate (q v w) (f : A.Gate B) (x) :
    k.radWin (M.r.tile B) q v w p a b (k.winGate M p a b w f x) =
      k.winGate M p a b v f (k.radWin (M.r.tile A) q v w p a b x) := by
  rw [winGate_eq, winGate_eq, radWin, radWin, ofDual_toDual, ofDual_toDual,
    ← Mor.seq_pull, ← Mor.seq_pull, ← AF.map_seq, ← AF.map_seq,
    radix, radix, wr_seq_wl]
  erw [wl_seq_wr]

theorem SetUp.winGate_raw {k : Seat R K} {M : MountOp S R} {p : Nat.Primes} {a b w : ℝ}
    (T : k.SetUp M w p a b) (f : A.Gate B) (x) :
    k.winGate M p a b w f (T.winRaw x) = T.winRaw (T.win.push f.port x) := by
  rw [T.winRaw_push, M.r.weaveWin_gate]
  rfl

theorem SetUp.winGate_le {k : Seat R K} {M : MountOp S R} {p : Nat.Primes} {a b w : ℝ}
    (T : k.SetUp M w p a b) (f : A.Gate B) {F x}
    (h : x ≤ k.aper (M.r.tile A) w p a b F) :
    k.winGate M p a b w f x ≤ k.aper (M.r.tile B) w p a b F := by
  obtain ⟨x, rfl⟩ := T.winRaw.surjective x
  rw [← T.show_aper] at h ⊢
  rw [T.winGate_raw, ← Visor.push_shade _ f.port, T.winRaw.le_iff_le, T.win.push_le_push]
  exact T.winRaw.le_iff_le.mp h

end Seat

namespace Pitch.Aperture.Print

variable {g : Geo} {k : Seat R g.K} {M : MountOp g.S R} {D : LowDeck k M g.F}
variable {c : Box} {v : Aperture g c} {q : Window} {u w : ℝ}
variable (π : v.Print D q u)

local notation "F" => Shape.thick (g.box Side.low c)
local notation "ap[" A "," i "]" => k.aper (M.r.tile A) i q.p (-q.b) (-q.a) F

theorem le (x : v.scene.Cut A) : π.send x ≤ ap[A, u] :=
  inf_eq_left.mp (by rw [← π.send_top, ← π.send_inf, inf_top_eq])

theorem gate (f : A.Gate B) (x : v.scene.Cut A) :
    π.send (v.scene.push f.port x) =
      k.winGate M q.p (-q.b) (-q.a) u f (π.send x) :=
  π.send_gate f x

variable (hd : D.Good) {r : Nat.Primes}

def down (H : Showing g k M q.p u c.band F)
    (hw : (F).mass < w) (l : ∀ A, k.Shuttle (M.r.tile A) r w u q.p F) :
    v.Print D q w where
  send {A} x := k.radWin (M.r.tile A) r w u q.p (-q.b) (-q.a) (π.send x)
  send_bot {_} := by rw [π.send_bot, (k.ferry_radWin ..).bot]
  send_top {_} := by rw [π.send_top, (l _).carry]
  send_inf x y := by rw [π.send_inf]; exact ((l _).fast ..).inf (π.le x) (π.le y)
  send_sup x y := by rw [π.send_sup, (k.ferry_radWin ..).sup]
  rk_send x := by rw [((l _).fast ..).rank_eq (π.le x), π.rk_send]
  send_beam x := by rw [π.send_beam]; exact (l _).sp_read _ _ (hd.normal x).read hw
  send_paint x := by rw [π.send_paint]; exact H.rad_title _ _ hw (l _) x
  send_gate f x := by rw [π.gate, k.rad_winGate]; rfl

include hd π in
theorem up (T : k.SetUp M w q.p (-q.b) (-q.a))
    (H : Showing g k M q.p w c.band F) (hu : (F).mass < u)
    (l : ∀ A, k.Shuttle (M.r.tile A) r u w q.p F) :
    Nonempty (v.Print D q w) := by
  let send {A} (x : v.scene.Cut A) :=
    ap[A,w] ⊓ k.radBack (M.r.tile A) r u w q.p (-q.b) (-q.a) (π.send x)
  have sub {A} (x : v.scene.Cut A) : send x ≤ ap[A,w] := inf_le_left
  have f A := (l A).fast (-q.b) (-q.a)
  have eq {A} (x : v.scene.Cut A) :
      k.radWin (M.r.tile A) r u w q.p (-q.b) (-q.a) (send x) = π.send x :=
    (f A).onto (by rw [(l A).carry]; exact π.le x)
  exact ⟨{
    send := send
    send_bot {_} := (f _).inj (sub _) bot_le (by rw [eq, π.send_bot, (f _).bot])
    send_top {_} := (f _).inj (sub _) le_rfl (by rw [eq, π.send_top, (l _).carry])
    send_inf x y := (f _).inj (sub _) (inf_le_left.trans (sub _))
      (by rw [eq, π.send_inf, (f _).inf (sub _) (sub _), eq, eq])
    send_sup x y := (f _).inj (sub _) (sup_le (sub _) (sub _))
      (by rw [eq, π.send_sup, (f _).sup, eq, eq])
    rk_send x := by rw [← (f _).rank_eq (sub x), eq, π.rk_send]
    send_beam x := (f _).inj (sub _)
      ((l _).sub _ _ ((hd.normal x).read.le_slot H.wide))
      (by rw [eq, π.send_beam]; exact ((l _).sp_read _ _ (hd.normal x).read hu).symm)
    send_paint x := (f _).inj (sub _) (H.zone_title _ _ x).1
      (by rw [eq, π.send_paint, H.rad_title _ _ hu (l _) x])
    send_gate g x := by
      change _ = k.winGate M q.p (-q.b) (-q.a) w g (send x)
      apply (f _).inj (sub _) (T.winGate_le g (sub x))
      rw [eq, π.gate, k.rad_winGate, eq]
  }⟩

open Filter

include hd π in
theorem move (T : k.SetUp M w q.p (-q.b) (-q.a))
    (H : Showing g k M q.p u c.band F) (hw : (F).mass < w) :
    Nonempty (v.Print D q w) := by
  obtain ⟨r, hr, ha, hn⟩ := (H.frequently_retained.and_eventually
    ((Seat.eventually_arc _ F).and (eventually_cofinite_ne q.p))).exists
  rcases le_total w u with h|h
  · exact ⟨π.down hd H hw (fun _ => H.shuttle _ H.hp hr hn ha hw.le h)⟩
  · exact π.up hd T (H.another H.watch hw) H.wide
      (fun _ => H.shuttle _ H.hp hr hn ha H.wide.le h)

end Pitch.Aperture.Print
end OAI.NumberTheory.Langlands.GaloisReciprocity
