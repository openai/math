module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Orchestra
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.ApertureOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.OctaveFrame
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Bargain

/-! Full sheet prices match across pitch shift. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Farm

open ArithmeticIntersections Probability.Langlands

/-- Pitch of first deep reading, relative to the final arc. -/
def offset (f : Farm P U) (p : Nat.Primes) (j : I → ℕ) (i : I) :=
  current p ((f i).m^70) - current p (j i)

variable {f : Farm P U} {j : I → ℕ}

lemma reach_offset (hj : f.s.Center j) (p : Nat.Primes) (l : ℕ) :
    f.Reach (fun i => f.offset p j i + l) := by
  filter_upwards [hj, f.large, f.s.eventual_m_ge l] with i hi h hl
  let m := (f i).m
  have bound : (m : ℤ)^70 + (j i : ℤ) + l ≤ (m : ℤ)^72 := by
    have b : (j i : ℝ) ≤ 2 * (f i).M^65 := by unfold Scale.M; exact_mod_cast hi.2
    have c : (l : ℝ) ≤ (f i).M := by unfold Scale.M; exact_mod_cast hl
    have a : (f i).M^70 + (j i : ℝ) + l ≤ (f i).M^72 := by
      linarith [h.grows 70 72,h.grows 65 72,h.grows 1 72,h.big 72]
    unfold Scale.M at a
    exact_mod_cast a
  have a := current_bounds p (j i)
  have b := current_bounds p (m^70)
  push_cast at b
  change |current p (m^70) - current p (j i) + (l : ℤ)| ≤ (m : ℤ)^72
  rw [abs_le]
  omega

variable {y : f.State} {k : f.Sky} {w : Window} {n : ℕ}
  {σ : P.Idx w.p ↪ Fin n} {Q : Cov.Point (Fin n)}

lemma now_eq (B : Pitch.Box) (a : Arc) (l : ℤ) (ha : B.band = pitched w.p a l)
    (i : I) (h : (f i).Fit) (hb : (focusBox k j w B i).Sound w.p) :
    ((y i).chord w.p σ Q).now (y i).y (k i) w (j i) a l B.age =
      (route y k j w B l).rate (f.offset w.p j) σ Q i +
      -((y i).water n Q).pair ((f i).c.tag (bank (f i).W σ) (-temp (f i).W)) := by
  unfold Reading.now
  have he : pitchedBox w.p a l B.age = B :=
    Box.ext ha.symm (pitch_age _ _ _ B.pos)
  rw [he]
  let A := focusBox k j w B i
  let T := A.stage (y i).y
  unfold Reading.price
  congr 1
  · let H := (y i).hot σ
    let F := fun (m : ℤ) (d : P.Idx w.p → ℤ) (u : A.Pane) =>
      H (fun t => (f i).row .low (A.rays m u (d t)))
    change T.cost ((y i).water n Q)
        (F (current w.p (j i)+l) (fun t => (f i).deep w.p t)) =
      T.cost ((y i).water n Q)
        (F l (fun t => f.offset w.p j i + t))
    congr 1
    funext u
    dsimp only [F,Aperture.rays,rebase]
    apply congrArg H
    funext t
    congr 2
    unfold Scale.deep offset
    omega
  · have hc := Bargain.cold_cost h.valid T hb.sound
      (bank (f i).W σ) (-temp (f i).W) ((y i).water n Q)
    rw [show T.rank = 1 from hb.rank, one_mul] at hc
    exact hc

/-- Center fairness for all chords on this window/embedding. -/
def Steady (y : f.State) (k : f.Sky) (j : I → ℕ)
    (w : Window) (σ : P.Idx w.p ↪ Fin n) :=
  ∀ Q a,
    let u := Frame.report (fun i => (y i).y) k (fun i => (y i).chord w.p σ Q) w a
    f.s.Valid u ∧ f.s.Fair j u

lemma Steady.rate (hs : Steady y k j w σ) (hj : f.s.Center j) (hf : f.Fit)
    (hc : Clear y k) (hp : w.p ∈ P.sig.good)
    {A B : Pitch.Box} {l : ℤ} (hA : A.band.len ≤ finalBandwidth)
    (pitch : B.band = pitched w.p A.band l) (age : ∃ d, A.age = octave d * B.age)
    (Q : Cov.Point (Fin n)) :
    Tendsto (fun i =>
      (route y k j w A 0).rate (f.offset w.p j) σ Q i -
      (route y k j w B l).rate (f.offset w.p j) σ Q i) U.f (𝓝 0) := by
  obtain ⟨a,ha⟩ := f.s.guard w.p j hA
  have g := (Frame.read_compare hj ha (hs Q a).1 (hs Q a).2 l 0 B.pos age).neg
  rw [neg_zero] at g
  refine g.congr' ?_
  filter_upwards [hc.window hf hp,hf.often] with i hi h
  rw [now_eq _ _ _ pitch _ h (hi _), now_eq _ _ _ (pitch_zero ..).symm _ h (hi _)]
  abel

end Farm
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
