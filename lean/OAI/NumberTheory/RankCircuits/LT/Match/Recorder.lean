module
public import OAI.NumberTheory.RankCircuits.LT.Match.Engine
public import OAI.NumberTheory.RankCircuits.LT.Match.Listen
public import OAI.NumberTheory.RankCircuits.LT.Match.Clef

/-! Record and read live states with lines. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

structure Recorder (P : Side m K) (A : Parcel K) (r : ℂ) (N : ℕ)
    extends Kernel.Tape P.s P.spin (P.D A) (panel K S) N where
  engine : P.Engine A r
  pos : 0 < N

variable {P : Side m K} {A : Parcel K} {r : ℂ} {N : ℕ}

lemma Side.Engine.record [Kernel.Playback] (e : P.Engine A r) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Recorder P A r (2*n)) := by
  filter_upwards [eventually_gt_atTop 0, Kernel.records (σ:=P.spin)
    e.ready e.gate.panel (.inr ⟨P.σ,rfl⟩)] with n hn tape
  exact ⟨⟨tape.some, e, by omega⟩⟩

namespace Recorder
variable (w : Recorder P A r N)

def live (i : w.I) : Prop := Note (w.v i) P.e.v.eK 1

abbrev Live := {i : w.I // w.live i}

lemma tun (i : w.I) : Tuned S (w.v i) where
  ne := w.nonzero i
  eig h := by
    obtain ⟨x,u,v⟩ := w.eigen h i
    exact ⟨x,⟨w.cont i,u⟩,w.cont i,v⟩

lemma dead {i} (h : ¬ w.live i) : Note (w.v i) P.e.v.eK 0 :=
  ((w.tun i).split _).resolve_right h

lemma main_note (i : w.I) : Note (w.v i) (P.D A) (w.t i) :=
  ⟨w.cont i,w.tone i⟩

lemma project {X} (h : X * P.Q = P.Q) (i : w.I) : Note (w.v i) X 1 :=
  (w.main_note i).project (w.tone_ne i) (w.engine.gate.hold h)

lemma pad (i : w.I) : P.W.act (w.v i) = w.v i :=
  (w.project P.Q_W i).play

lemma performed (i : w.Live) : ∃ l : Line K S, Plays (w.v i) l :=
  (w.tun i).line (fun j => by
    by_cases h : j = P.e
    · subst j; exact i.2
    exact w.project (P.Q_ball h) i)

def line (i : w.Live) : Line K S := (w.performed i).choose

lemma performs (i : w.Live) : Plays (w.v i) (w.line i) := (w.performed i).choose_spec

lemma root (i : w.Live) : P.Root (w.line i) :=
  P.rooted (w.performs i) (w.nonzero i)
    (P.D_core (w.periodic i) (w.main_note i) (w.tone_ne i))

def weight (i : w.I) : ℂ := w.ξ i * w.t i ^ N

def feed : Tape (Chan E S) w.Live where
  w i := w.weight i
  summable := w.toTape.summable.comp_injective Subtype.val_injective
  read i := P.read (w.line i)
  bdd c := by
    obtain ⟨C,b⟩ := Kernel.response_bound (P.raw c)
    exact ⟨C,fun i => b _ (w.cont i) (w.bounded i) (w.nonzero i) _
      (P.raw_note (w.performs i) c).eqn⟩
  real i c := (w.tun i).real P (w.performs i) (w.root i) c

abbrev Hit := {i : w.Live // w.feed.read i = m.target}

lemma clef (i : w.Hit) : P.Clef (w.line i.1) (w.v i.1) :=
  ⟨w.performs _,⟨w.root _,i.2⟩,w.nonzero _,w.bounded _,w.periodic _,w.cusp _,w.pad _⟩

lemma tag (i : w.Hit) : w.t i.1 = r :=
  (w.main_note _).unique
    (w.engine.gate.D_note (w.performs _) (w.clef i).mark (w.pad _))
    (w.nonzero _)

lemma wake {l f} (h : P.Clef l f) : ∃ i : w.Hit, w.line i.1 = l := by
  obtain ⟨j,_,e⟩ := w.covers h.plays.cont h.bounded h.periodic h.ne
    (w.engine.gate.D_note h.plays h.mark h.pad).eqn w.engine.loud
  have a : Plays (w.v j) l :=
    h.plays.transfer fun _ hx _ n => ⟨w.cont j,e _ hx _ n.eqn⟩
  let i : w.Live := ⟨j,a.sphere _⟩
  have eq := (w.performs i).unique a (w.nonzero j)
  refine ⟨⟨i,?_⟩,eq⟩
  change P.read (w.line i) = _
  rw [eq,h.mark.read]

lemma atom (fix : ∀ i : w.Hit, ∀ g, w.v i.1 (P.spin g) = w.v i.1 g) :
    w.feed.atom m.target = Nat.card w.Hit * r ^ N := by
  apply Tape.atom_eq
  intro i hi
  let j : w.Hit := ⟨i,hi⟩
  change w.ξ j.1 * w.t j.1 ^ N = _
  rw [w.tag j,w.fixed (fix j),one_mul]

end Recorder

end OAI.NumberTheory.RankCircuits.LT.Match
