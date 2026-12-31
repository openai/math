module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Price
public import OAI.CategoryTheory.Langlands.TensorAll

/-!
# Finite books

Build stacks on given machines. Realize any support; directedness.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open CategoryTheory.Langlands

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

def token : Bonus N := ⟨tUnit N, by rw [len_tUnit]; exact zero_lt_one⟩

namespace Arc

/-- Turn on a batch of permanent pins. -/
abbrev tabs (D : Arc M N) (f : B.pos ↪ A.pos) (c : B.pos → Bonus N) : Loom D.P A :=
  ⟨B, fun j => D.tab (c j) (f j)⟩

namespace Stack
variable {p c p' c'}

/-- No pins. -/
def panel (p : A.pos → Bool) (c) (h : ∀ i, p i = false) :
    D.Stack (Panel D.P A) p c where
  loc := ⟨fun j => Empty.elim j, fun {j} => Empty.elim j⟩
  lab j := Empty.elim j
  range i := ⟨by rw [h]; simp, by rintro ⟨j,_⟩; exact Empty.elim j⟩

/-- New anchors without pins. -/
def plus (s : D.Stack m p c) (k : A.pos → Bonus N) :
    D.Stack (m.plus A) (Sum.elim p (fun _ => false)) (Sum.elim c k) where
  loc := s.loc.trans (fstA ..)
  lab j := by
    change Plug.plug _ (m.pins.lab j) = _
    rw [s.lab]
    rfl
  range
    | .inl i => by
      change p i = true ↔ ∃ j, Sum.inl (s.loc j) = _
      simp [s.range]
    | .inr i => by
      change false = true ↔ ∃ j, Sum.inl (s.loc j) = _
      simp


def take (s : D.Stack m p c) (f : B.pos ↪ m.A.pos) (hf : ∀ j, p (f j) = false)
    (p' : m.A.pos → Bool) (hp : ∀ i, p' i = true ↔ p i = true ∨ i ∈ Set.range f) :
    D.Stack (m.take (D.tabs f (c ∘ f))) p' c where
  loc := ⟨Sum.elim s.loc f, by
    rw [Sum.elim_injective]
    refine ⟨s.loc.injective, f.injective, fun i j e => ?_⟩
    simpa [e, hf] using s.perm i⟩
  lab
    | .inl j => s.lab j
    | .inr _ => rfl
  range i := show _ ↔ i ∈ Set.range (Sum.elim s.loc f) by
    rw [hp, s.range, Set.mem_range, Set.mem_range, Set.mem_range, Sum.exists]; rfl

def pair (s : D.Stack m p c) (t : D.Stack n p' c') :
    D.Stack (m.pair n) (Sum.elim p p') (Sum.elim c c') where
  loc := s.loc.sumMap t.loc
  lab
    | .inl j => by
      change Plug.plug _ (m.pins.lab j) = _
      rw [s.lab]
      rfl
    | .inr j => by
      change Plug.plug _ (n.pins.lab j) = _
      rw [t.lab]
      rfl
  range
    | .inl i => by
      change p i = true ↔ ∃ j, Sum.map s.loc t.loc j = _
      simp [s.range, Sum.exists]
    | .inr i => by
      change p' i = true ↔ ∃ j, Sum.map s.loc t.loc j = _
      simp [t.range, Sum.exists]

end Stack

lemma stock (D : Arc M N) (p : A.pos → Bool) (c : A.pos → Bonus N) :
    ∃ pins, Nonempty (D.Stack ⟨A,pins⟩ p c) := by
  let e := tAll.index {i // p i = true}
  let f := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨D.tabs f (c ∘ f), ⟨f, fun i => ?_, fun _ => rfl⟩⟩
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i,hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j, rfl⟩; exact (e j).prop

end Arc

namespace Book

variable {g : Gallery D}

def panel (site : A.pos ↪ g.Site ι) (h : ∀ i, g.perm (site i).2 = false) :
    Book g ι (Panel D.P A) :=
  ⟨site, .panel _ _ h⟩

def empty (g : Gallery D) (ι : Type) : Book g ι (Panel D.P .one) :=
  panel ⟨fun j => Empty.elim j, fun {j} => Empty.elim j⟩ fun j => Empty.elim j

lemma cover {S : Set (g.Site ι)} (h : S.Finite) :
    ∃ m, ∃ b : Book g ι m, b.support = S := by
  have := h.fintype
  let e := tAll.index S
  let f := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨pins, s⟩ := D.stock (fun i => g.perm (f i).2) (fun i => (g.v (f i).2).2)
  exact ⟨⟨_, pins⟩, ⟨f, s.some⟩, (e.surjective.range_comp Subtype.val).trans (Subtype.range_val)⟩


lemma finite (b : Book g ι m) : b.support.Finite := Set.finite_range _

lemma joint (b : Book g ι m) (b' : Book g ι n) :
    ∃ d, ∃ s : Book g ι d, (∃ i, b.Into s i) ∧ (∃ j, b'.Into s j) := by
  obtain ⟨d,s,h⟩ := cover (b.finite.union b'.finite)
  exact ⟨d,s, exists_into (h.symm ▸ Set.subset_union_left),
    exists_into (h.symm ▸ Set.subset_union_right)⟩

end Book
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
