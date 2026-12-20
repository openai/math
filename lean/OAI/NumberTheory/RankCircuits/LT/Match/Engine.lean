module
public import OAI.NumberTheory.RankCircuits.LT.Match.Head
public import OAI.NumberTheory.RankCircuits.LT.Match.Rack
public import OAI.NumberTheory.RankCircuits.LT.Kernel.Playback

/-! The parabolic dispatch engine. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

namespace Side
variable (P : Side m K)

def D (A : Parcel K) : Parcel K := A * P.Q * bell P.C

def M (A : Parcel K) : Parcel K := A * P.R

structure Engine (A : Parcel K) (r : ℂ) : Prop where
  gate : P.Gate A r
  loud : r ≠ 0
  ready : Kernel.DeckReady P.s (P.D A)

namespace Gate
variable {P} {A : Parcel K} {r : ℂ} (a : P.Gate A r)
include a

lemma M_local : (P.M A).Local P.e.away :=
  a.away.mul P.R_local

lemma factor : P.D A = P.e.v.eI * P.M A * bell P.C := by
  rw [D,Q, ← mul_assoc A, (a.comm (Quiet.iw _)).eq, mul_assoc _ A, M]

lemma D_self : star (P.D A) = P.D A :=
  self_mul (self_mul a.self P.Q_self (a.comm P.Q_quiet)) P.cap.self_bell
    (bell_commute ..).symm

lemma D_level : Ade.leftLevel K (P.D A) := by
  rw [D,(a.comm P.Q_quiet).eq]
  exact (P.Q_level.mul_right _).mul_right _

lemma hold {X} (h : X * P.Q = P.Q) : X * P.D A = P.D A := by
  rw [D,(a.comm P.Q_quiet).eq]
  exact absorb_mul (absorb_mul h _) _

lemma panel : Kernel.PanelReady (P.D A) (panel K S) where
  compatible _ h :=
    (((a.quiet.mul P.Q_quiet).mul (Quiet.bell _)) h).symm
  commute _ h _ k := Gen.quiet h k
  stable _ h := Gen.star h

lemma turn {X : Parcel K} (h : X.Local {P.e.loc})
    (c : Commute X P.e.v.eI) : Commute X (P.D A) := by
  rw [a.factor]
  exact (c.mul_right (h.commute a.M_local P.e.disjoint_away)).mul_right
    (bell_commute ..).symm

lemma skip (n N : ℕ) :
    P.spike n * P.D A ^ N = P.spike n * P.M A ^ N * bell (P.C ^ N) := by
  have c := P.e.v.eI_local.commute a.M_local P.e.disjoint_away
  have ec : P.spike n * P.e.v.eI ^ N = P.spike n := by
    induction N with
    | zero => rw [pow_zero,mul_one]
    | succ _ ih => rw [pow_succ, ← mul_assoc, ih]; exact P.e.v.CI_mul_eI ..
  rw [a.factor, (bell_commute ..).symm.mul_pow, c.mul_pow,
      ← mul_assoc, ← mul_assoc, ec, map_pow]

lemma D_note {f l} (p : Plays f l) (m : P.Mark l) (w : P.W.act f = f) :
    Note f (P.D A) r := by
  have c := Note.played p.cont (P.cap.preserve p.cont (P.core p m.root))
  simpa only [D,mul_one] using ((a.note p m).mul (P.Q_note p w)).mul c

end Gate

lemma D_core {A f z} (hp : Kernel.Periodic P.s f)
    (a : Note f (P.D A) z) (hz : z ≠ 0) : Core P.H f := by
  have h := P.cap.enforce a.cont (fun x g => by
    rw [show GL2.scalar (Ade.diagU x) = Ade.diagG (GL2.scalar x) from
      (GL2.map_scalar ..).symm]
    exact hp.main ..) hp.center
  replace h := h.after (A * P.Q)
  rw [← mul_act _ _ a.cont, ← D, a.eqn] at h
  exact fun _ hc _ => mul_left_cancel₀ hz (h _ hc _)

/-- Stabilizer windows needed at bad spots. -/
def windows : Arch.Windows K where
  atPlace _ v := {x | point (v.place.postG x) * P.Q = P.Q}
  nhds := by
    intro p v
    have t := v.place.continuous_postG.tendsto 1
    rw [map_one] at t
    refine (t.eventually (Ade.level_iff.mp P.Q_level)).mono fun x h => h ?_
    rw [Place.postG_def]
    exact Ade.getG_postG_of_ne (show none ≠ some p by simp) _

def HushChime (b : Arch.Chimes (Spot E none)) (j : Key E S) :=
  b.Mutes S P.windows P.H P.arch (P.dest j).v

lemma kills_chime {j} (hs : m.plain j) {b} (mute : P.HushChime b j) (A) :
    Kernel.Kills P.s (P.D (A * P.chime b j)) := by
  intro f hf up dg rat dial
  let g := (P.Q * bell P.C).act f
  have cg : Continuous g := continuous_act _ hf
  have core : Core P.H g := by
    unfold g
    rw [mul_act _ _ hf]
    exact (P.cap.enforce hf rat dial).after _
  have inherit' {x} (h : ∀ y, f (x*y) = f y) (y) : g (x*y) = g y := by
    simp only [g,act_eq,mul_assoc,h]
  have right {x} (h : point x * P.Q = P.Q) (y) : g (y*x) = g y := by
    rw [← point_act _ cg]
    unfold g
    rw [← mul_act _ _ hf, ← mul_assoc, h]
  have kill : (P.chime b j).act g = 0 := by
    refine mute g cg (fun x => inherit' (up x)) (fun x => inherit' (dg x)) core ?_ ?_ ?_
    · intro k hk
      exact right (absorb ((P.dest j).v.point_mul_eK hk) (P.Q_ball (P.plain_away hs)))
    · intro q hq v k hk
      exact right (absorb (v.point_mul_eI hk) (P.Q_iw ⟨q,hq,v⟩))
    · exact fun _ _ _ _ hk => right hk
  rw [D, mul_assoc, mul_act _ _ hf]
  change (A * P.chime b j).act g = _
  rw [mul_act _ _ cg, kill, act_zero]

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
