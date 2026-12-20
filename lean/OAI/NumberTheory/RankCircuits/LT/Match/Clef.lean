module
public import OAI.NumberTheory.RankCircuits.LT.Match.Line
public import OAI.NumberTheory.RankCircuits.LT.Match.Setup
public import OAI.NumberTheory.RankCircuits.LT.Match.Descent
public import OAI.NumberTheory.RankCircuits.LT.Kernel.Tape

/-! Marked performances as pinned singers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

def Line.pack (S) (ω : (Ade K)ˣ →* ℂ) (b : Tones K) : Line K S :=
  ⟨ω, fun j => b j.p j.v, fun _ _ => 1⟩

namespace Side

variable (P : Side m K)

structure Clef (l : Line K S) (f : GL2 (Ade K) → ℂ) : Prop where
  plays : Plays f l
  mark : P.Mark l
  ne : f ≠ 0
  bounded : ∃ B, ∀ g, ‖f g‖ ≤ B
  periodic : Kernel.Periodic P.s f
  cusp : Cuspidal f
  pad : P.W.act f = f

variable {P} {ω : (Ade K)ˣ →* ℂ} {b : Tones K} {f : GL2 (Ade K) → ℂ}

lemma Clef.sing (h : P.Clef (.pack S ω b) f) : Singer S ω b f where
  continuous := h.plays.cont
  bounded := h.bounded
  rational := h.periodic.main
  center := h.plays.center_eq
  knob v k := (h.plays.knob v k).play
  sph p hp v := (h.plays.sphere ⟨p,hp,v⟩).play
  tone p hp v := (h.plays.tone ⟨p,hp,v⟩).eqn
  cusp := h.cusp

lemma clef_of (h : P.Mark (.pack S ω b)) (att : Attuned S ω b P.W) :
    ∃ f, P.Clef (.pack S ω b) f := by
  obtain ⟨f,s,ne,pad⟩ := att
  have a : Plays f (.pack S ω b) := {
    center z := ⟨s.continuous, funext fun g => by
      rw [point_act _ s.continuous, s.center]; rfl⟩
    sphere j := .played s.continuous (s.sph _ j.mem _)
    tone j := ⟨s.continuous,s.tone _ j.mem _⟩
    knob v k := .played s.continuous (s.knob v k) }
  exact ⟨f,a,h,ne,s.bounded,
    Kernel.periodic_of s.rational (P.core a h.root _ P.cap.has),
    s.cusp,pad⟩

lemma Mark.pack {l} (h : P.Mark l) : ∃ ω b, l = Line.pack S ω b := by
  refine ⟨l.center, fun p v => if hp : p ∈ S then l.tone ⟨p,hp,v⟩ else 0,
    Line.ext rfl (funext fun j => ?_) (funext fun v => funext fun k => h.knob v k)⟩
  simp [Line.pack, j.mem]

lemma pack_mark :
    P.Mark (.pack S ω b) ↔ (∀ z ∈ P.H, ω z = 1) ∧
      ∀ j, m.freq j = adams (P.k j) (b _ (P.dest j).v) (ω (P.dest j).v.P) :=
  ⟨fun h => ⟨h.root,fun j => (congrFun h.read (.land j)).symm⟩,
    fun h => ⟨h.1, funext fun | .sky .. => rfl | .land j => (h.2 j).symm⟩⟩

end Side

def Lands (t : Flight K E) (S) (a : Tones E) (l : Line K S) : Prop :=
  ∃ ω b, t.Down S a ω b ∧ l = Line.pack S ω b

/-- A setup at an attained peak. -/
structure Peak {t : Flight K E} (p : Setup t S) (a : Tones E) : Prop where
  summit : t.Summit S a
  freq (j : Key E S) : a j.p j.v = p.freq j
  top : Attuned S 1 a p.W
  stable : p.W.push (Ade.mapG t.job) = p.W

namespace Peak
variable {t : Flight K E} {p : Setup t S} {a : Tones E} (h : Peak p a)
include h

lemma top_line {l} (m : p.up.Mark l) : l = Line.pack S 1 a := by
  refine Line.ext (DFunLike.ext _ _ fun z => m.root z trivial)
    (funext fun j => ?_) (funext fun v => funext fun k => m.knob v k)
  have e : adams 1 (l.tone j) (l.center j.v.P) = p.freq j := congrFun m.read (.land j)
  rw [adams_one, ← h.freq] at e
  exact e

lemma top_claim : ∃ f, p.up.Clef (.pack S 1 a) f := by
  refine Side.clef_of (Side.pack_mark.mpr ⟨fun _ _ => rfl, fun j => ?_⟩) h.top
  change p.freq j = adams 1 (a j.p j.v) 1
  rw [adams_one, h.freq]

lemma top_sing {l f} (c : p.up.Clef l f) : Singer S 1 a f := by
  rw [h.top_line c.mark] at c
  exact c.sing

lemma lands {l f} (c : p.down.Clef l f) : Lands t S a l := by
  obtain ⟨ω,b,rfl⟩ := c.mark.pack
  obtain ⟨r,k⟩ := Side.pack_mark.mp c.mark
  exact ⟨ω,b,⟨⟨f,c.sing,c.ne⟩,fun x => r _ ⟨x,rfl⟩,fun q hq w =>
    (h.freq ⟨q,hq,w⟩).trans (k _)⟩,rfl⟩

lemma claim {ω b} (d : t.Down S a ω b) (att : Attuned S ω b p.V) :
    ∃ f, p.down.Clef (.pack S ω b) f := by
  refine Side.clef_of (Side.pack_mark.mpr ⟨?_,fun j => ?_⟩) att
  · rintro _ ⟨x,rfl⟩
    exact d.norm _
  · exact (h.freq j).symm.trans (d.tone _ j.mem j.v)

end Peak

/-- The set of descending lines is nonempty and has size at most d. -/
structure Bundle (t : Flight K E) (S : Set Nat.Primes) (a : Tones E) : Prop where
  descend : ∃ ω b, t.Down S a ω b
  small (s : Finset (Line K S)) (h : ∀ l ∈ s, Lands t S a l) : s.card ≤ t.d

end OAI.NumberTheory.RankCircuits.LT.Match
