module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fleet
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Trip.Convex
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.UL.Chord

/-!
# The adaptive broadcast invariant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Set

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} {B : Book D}

open UL Filter Topology

namespace Fleet
variable {m n : ℕ}

abbrev Rates (F : Fleet B m) := (Fin B.n → ℝ) → F.Pos

/-- Adaptive induction invariant. The references work universally:
along any wire, the new fleet has the correct adaptive quotes provided
it already had all relevant deterministic quotes. -/
structure Broadcast (F : Fleet B m) (T : Tape E B) (R : F.Rates) (o : Side → F.Pos) : Prop where
  chord : Chord F.u T.t (o .l) (o .m) (o .r)
  sends {n : ℕ} {G : Fleet B n} (W : Wire F G) (z) (hz : z ∈ B.zone)
    (det : ∀ y ∈ B.zone, (∀ j : Fin B.n, m ≤ j.val → y j = z j) →
      G.Quotes (W.apply (R y)) (fun k => B.read k y)) (s) :
    G.Quotes (W.apply (o s)) (T.echo s m z)

/-- Deterministic quotes in this fleet. -/
def Ready (F : Fleet B m) (R : F.Rates) : Prop :=
  ∀ z ∈ B.zone, F.Quotes (R z) (fun k => B.read k z)

theorem broadcast_zero (F : Fleet B 0) (T : Tape E B) (R : F.Rates)
    (h : ∀ z ∈ B.zone, R z = R B.lo) :
    F.Broadcast T R (fun _ => R B.lo) where
  chord := .of_eq (fun i => by simp)
  sends W z hz d s := by
    rw [← h z hz]
    exact (d z hz (fun _ _ => rfl)).congr (fun _ _ => by unfold Tape.echo Tape.paint; simp)

variable {F : Fleet B m} {T : Tape E B} {R : F.Rates} {o : Side → F.Pos}


/-- Intrinsic application, packaged in chosen charts. -/
structure Show (F : Fleet B m) (T : Tape E B) (o : Side → F.Pos) where
  chord : Chord F.u T.t (o .l) (o .m) (o .r)
  chart (s : Side) : F.Port (o s)
  read (s : Side) (t : Tag B m) :
    Reads (chart s) (F.action (o s) t) (t.val (T.reading s))
  mean (k : B.K) : B.mean.expect (T.reading .m k) =
    (1-T.t.val)*B.mean.expect (T.reading .l k) + T.t.val*B.mean.expect (T.reading .r k)

def TrueMean (T : Tape E B) :=
  ∀ k, B.mean.expect (T.reading .m k) =
    (1-T.t.val)*B.mean.expect (T.reading .l k) + T.t.val*B.mean.expect (T.reading .r k)

theorem Broadcast.intrinsic (h : F.Broadcast T R o) (ok : F.Ready R)
    (a : TrueMean T) : Nonempty (F.Show T o) := by
  have q s : F.Quotes (o s) (T.reading s) :=
    (h.sends (.refl F) _ T.lo (fun _ hy _ => ok _ hy) s).congr
      (fun _ hk => T.early s hk T.lo)
  exact ⟨⟨h.chord,fun s => (q s).choose,fun s => (q s).choose_spec,a⟩⟩

namespace Show

variable (S : F.Show T o)

def trip : Trip F.u T.t (o .l) (o .m) (o .r) B.mean B.mean B.mean :=
  ⟨S.chord,S.chart .l,S.chart .m,S.chart .r⟩


theorem mark_read (k) (hk : (B.stage k).val < m) :
    S.trip.Mark (T.reading .l k) (T.reading .m k) (T.reading .r k) := by
  intro c
  refine S.trip.adds_scaled (fun d hd => ?_) c (.inr (S.mean k).le)
  let t : Tag B m := ⟨k,d,hk,hd⟩
  exact ⟨_,fun i => F.st i t, S.read _ t,S.read _ t,S.read _ t⟩

private theorem obs {n : ℕ} (hn : n ≤ m)
    (hp : ∀ j : Fin B.n, j.val < n →
      S.trip.Mark (T.price .l j) (T.price .m j) (T.price .r j)) (f g h)
    (ho : B.Obs (T.price .l) (T.price .m) (T.price .r) n f g h) :
    S.trip.Mark f g h := by
  intro c
  cases ho with
  | price d j k =>
    rw [smul_smul,smul_smul,smul_smul]
    exact hp j k _
  | read d k e =>
    rw [smul_smul,smul_smul,smul_smul]
    exact S.mark_read k (lt_of_lt_of_le e hn) _

theorem mark (i : Fin B.n) (hi : i.val ≤ m) :
    S.trip.Mark (T.price .l i) (T.price .m i) (T.price .r i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    exact S.trip.mark_of_cone (S.obs hi
      (fun j k => ih j k (k.le.trans hi))) (T.protocol.causal _)


include S in
theorem comparison (hn : B.n ≤ m) :
    MaxConvex B.mean.expect B.mean.expect B.mean.expect T.t
      (B.Obs (T.price .l) (T.price .m) (T.price .r) B.n) :=
  S.trip.comparison (fun f g h ho c _ =>
    S.obs hn (fun _ k => S.mark _ (k.le.trans hn)) f g h ho c)

theorem across (i : Fin B.n) (hi : i.val ≤ m) (c : ℝ)
    (x : Side → F.Pos)
    (h : ∀ s, Names (S.chart s) (x s) (c • T.price s i)) :
    Approx F.u (x .m) (fun j => blend T.t (x .l j) (x .r j)) := by
  obtain ⟨p,q,l,u,r⟩ := (S.mark i hi).exact c
  obtain ⟨_,a,b⟩ := h .l
  obtain ⟨_,d,e⟩ := h .r
  rw [((S.chart .l).eq_iff a l).mpr rfl] at b
  rw [((S.chart .r).eq_iff d r).mpr rfl] at e
  exact (h .m).approx ⟨_,u,S.chord.across b e⟩

end Show
end Fleet
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
