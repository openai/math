module

public import OAI.NumberTheory.Langlands.Rack.Mark
public import OAI.NumberTheory.Langlands.Words

/-!
# Maximal joint extensions

Joint comparisons are of finite character (monomials). We pass
to maximal extensions to freely iterate the Mark operation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Rack

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} {A B : Row C}
  {J : JensenTest Ω} {S : LMS C} {g g' m : Gens S Ω}
  {x : Ω → S A} {y : Ω → S B}

abbrev MaxRack (J : JensenTest Ω) (S : LMS C) (m : Gens S Ω) :=
  Maximal (Joint J S) m

lemma Word.of_le_gen {H} (hx : Word H S g x) (h : g ≤ g') :
    Word H S g' x :=
  hx.subst fun _hx => .var (h _ _hx)

lemma Word.of_directed {H} {c : Set (Gens S Ω)} (hne : c.Nonempty)
    (hd : DirectedOn (· ≤ ·) c)
    (hx : Word H S (fun A => {x | ∃ m ∈ c, x ∈ m A}) x) :
    ∃ m ∈ c, Word H S m x := by
  induction hx with
  | var hx =>
    obtain ⟨m, hm, hx⟩ := hx
    exact ⟨m, hm, .var hx⟩
  | const z =>
    obtain ⟨m, hm⟩ := hne
    exact ⟨m, hm, .const z⟩
  | act e _ ih =>
    obtain ⟨m, hm, hx⟩ := ih
    exact ⟨m, hm, .act e hx⟩
  | shift e _ ih =>
    obtain ⟨m, hm, hx⟩ := ih
    exact ⟨m, hm, .shift e hx⟩
  | sum e _ _ ih ih' =>
    obtain ⟨_, hu, hx⟩ := ih
    obtain ⟨_, hv, hy⟩ := ih'
    obtain ⟨m, hm, h, h'⟩ := hd _ hu _ hv
    exact ⟨m, hm, .sum e (hx.of_le_gen h) (hy.of_le_gen h')⟩
  | mul _ _ ih ih' =>
    obtain ⟨_, hu, hx⟩ := ih
    obtain ⟨_, hv, hy⟩ := ih'
    obtain ⟨m, hm, h, h'⟩ := hd _ hu _ hv
    exact ⟨m, hm, .mul (hx.of_le_gen h) (hy.of_le_gen h')⟩

theorem Joint.exists_max (hg : Joint J S g) :
    ∃ m, g ≤ m ∧ MaxRack J S m := by
  refine zorn_le_nonempty₀ {g | Joint J S g} ?_ g hg
  intro c hc hd y hy
  refine ⟨(fun A => {x | ∃ m ∈ c, x ∈ m A}), ?_, fun m hm _ _ hx => ⟨m, hm, hx⟩⟩
  change ∀ m ∈ c, Joint J S m at hc
  constructor
  · rintro _ _ ⟨m, hm, hx⟩
    exact (hc m hm).bounded hx
  · rintro _ _ ⟨m, hm, hx⟩
    exact (hc m hm).rank hx
  · intro A x hx
    obtain ⟨m, hm, hx⟩ := hx.of_directed ⟨y, hy⟩ hd.directedOn
    exact (hc m hm).test hx

def marked (J : JensenTest Ω) (S : LMS C) (g : Gens S Ω) : Gens S Ω :=
  fun _ => {x | Mark J S g x}

theorem le_marked : g ≤ marked J S g :=
  fun _ _ hx => Mark.of_mem hx


theorem MaxRack.marked_le (hm : MaxRack J S m) (h : g ≤ m) :
    marked J S g ≤ m :=
  fun _ _ hx => hx h hm

/-- All marks are simultaneously jointly addable. -/
theorem Joint.marked (hg : Joint J S g) : Joint J S (marked J S g) := by
  obtain ⟨m, h, hm⟩ := hg.exists_max
  exact hm.1.mono (hm.marked_le h)

theorem Joint.of_mark (hg : Joint J S g)
    (h : ∀ {A} {x}, x ∈ g' A → Mark J S g x) :
    Joint J S g' :=
  hg.marked.mono fun _ _ hx => h hx

theorem Mark.transfers (hx : Mark J S g x)
    (h : ∀ {A} {x}, x ∈ g A → Mark J S g' x) :
    Mark J S g' x :=
  fun _ hg hm => hx (fun _ _ hy => h hy hg hm) hm

theorem Mark.bounded (hx : Mark J S g x) (hg : Joint J S g) :
    HasBound x :=
  hg.marked.bounded hx

theorem Mark.rank (hx : Mark J S g x) (hg : Joint J S g) :
    J.source (fun s => rk (x s)) = rk (x J.center) :=
  hg.marked.rank hx

/-- Closed under monomial operations. -/
structure ClosedRack (J : JensenTest Ω) (S : LMS C) (g : Gens S Ω) : Prop where
  of_word {A : Row C} {x : Ω → S A} : In J S g x → x ∈ g A

namespace ClosedRack

variable (hc : ClosedRack J S m)
include hc

theorem const (z : S A) : (fun _ => z) ∈ m A :=
  hc.of_word (.const z)

theorem act (e : A.Iso B) (hx : x ∈ m A) :
    (fun t => S.act e (x t)) ∈ m B :=
  hc.of_word (.act e (.var hx))

theorem sum (a : A.Same B) (hx : x ∈ m A) (hy : y ∈ m B) :
    (fun t => S.sum a (x t) (y t)) ∈ m a.sum :=
  hc.of_word (.sum a (.var hx) (.var hy))

theorem mul (hx : x ∈ m A) (hy : y ∈ m B) :
    (fun t => S.mul (x t) (y t)) ∈ m (A * B) :=
  hc.of_word (.mul (.var hx) (.var hy))

theorem shift {h} (hh : h ∈ J.h) (hx : x ∈ m A) :
    (fun t => shift (x t) (h t)) ∈ m A :=
  hc.of_word (.shift hh (.var hx))

end ClosedRack

theorem MaxRack.closed (hm : MaxRack J S m) : ClosedRack J S m :=
  ⟨fun hx => hm.2 hm.1.on_words (fun _ _ hx => .var hx) _ hx⟩

theorem closed_marked : ClosedRack J S (marked J S g) := by
  constructor
  intro _ _ hx _ h hm
  change MaxRack J S _ at hm
  exact hm.closed.of_word (hx.of_le_gen (hm.marked_le h))

namespace Mark

theorem of_word (hx : In J S g x) : Mark J S g x :=
  closed_marked.of_word (hx.of_le_gen le_marked)

theorem const (z : S A) : Mark J S g (fun _ => z) :=
  of_word (.const z)

theorem act (hx : Mark J S g x) (e : A.Iso B) :
    Mark J S g (fun t => S.act e (x t)) :=
  closed_marked.act e hx

theorem sum (hx : Mark J S g x) (a : A.Same B) (hy : Mark J S g y) :
    Mark J S g (fun t => S.sum a (x t) (y t)) :=
  closed_marked.sum a hx hy

theorem mul (hx : Mark J S g x) (hy : Mark J S g y) :
    Mark J S g (fun t => S.mul (x t) (y t)) :=
  closed_marked.mul hx hy

theorem shift (hx : Mark J S g x) {h} (hh : h ∈ J.h) :
    Mark J S g (fun t => shift (x t) (h t)) :=
  closed_marked.shift hh hx

end OAI.NumberTheory.Langlands.Rack.Mark
