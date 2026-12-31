module

public import OAI.NumberTheory.Langlands.Tensor.Format.Local

/-!
# Scored formats

Convenience type bundling an additive score with a format. Used in the interface
for countable-sheet prices.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

structure SFormat (X α : Type) where
  fmt : Format X α
  score : α → ℝ
  valid : fmt.LocalSum score

namespace SFormat

variable {X Y α β ι : Type}

@[ext] lemma ext {s t : SFormat X α}
    (hf : ∀ x a b, s.fmt.eqAt x a b ↔ t.fmt.eqAt x a b)
    (hs : ∀ a, s.score a = t.score a) : s = t := by
  have he := Format.ext hf
  have h := funext hs
  cases s; cases t
  cases he
  cases h
  rfl

def pull (s : SFormat X β) (f : α ↪ β) : SFormat X α where
  fmt := s.fmt.pull f
  score i := s.score (f i)
  valid := s.valid.pull f
@[simp] theorem pull_fmt (s : SFormat X β) (f : α ↪ β) :
    (s.pull f).fmt = s.fmt.pull f := rfl
@[simp] theorem pull_score (s : SFormat X β) (f : α ↪ β) (i : α) :
    (s.pull f).score i = s.score (f i) := rfl

def single (x : X) (f : α → ℝ) : SFormat X α where
  fmt := .single x
  score := f
  valid := .single x f
@[simp] theorem single_fmt (x : X) (f : α → ℝ) :
    (single x f).fmt = .single x := rfl
@[simp] theorem single_score (x : X) (f : α → ℝ) :
    (single x f).score = f := rfl

def triv [Subsingleton α] : SFormat X α where
  fmt := .triv
  score _ := 0
  valid := .const _
@[simp] theorem triv_fmt [Subsingleton α] :
    (triv : SFormat X α).fmt = .triv := rfl
@[simp] theorem triv_score [Subsingleton α] (a : α) :
    (triv : SFormat X α).score a = 0 := rfl

def prod (s : SFormat X α) (t : SFormat X β) : SFormat X (α × β) where
  fmt := s.fmt.prod t.fmt
  score i := s.score i.1 + t.score i.2
  valid := s.valid.prod t.valid
@[simp] theorem prod_fmt (s : SFormat X α) (t : SFormat X β) :
    (s.prod t).fmt = s.fmt.prod t.fmt := rfl
@[simp] theorem prod_score (s : SFormat X α) (t : SFormat X β) (i) :
    (s.prod t).score i = s.score i.1 + t.score i.2 := rfl

def map (s : SFormat X α) (f : X → Y) : SFormat Y α where
  fmt := s.fmt.map f
  score := s.score
  valid := s.valid.map f
@[simp] theorem map_fmt (s : SFormat X α) (f : X → Y) :
    (s.map f).fmt = s.fmt.map f := rfl
@[simp] theorem map_score (s : SFormat X α) (f : X → Y) :
    (s.map f).score = s.score := rfl

def shift (s : SFormat X α) (c : ℝ) : SFormat X α where
  fmt := s.fmt
  score i := s.score i + c
  valid := s.valid.add (.const c)
@[simp] theorem shift_fmt (s : SFormat X α) (c : ℝ) : (s.shift c).fmt = s.fmt := rfl
@[simp] theorem shift_score (s : SFormat X α) (c : ℝ) (i) :
    (s.shift c).score i = s.score i + c := rfl

def scale (s : SFormat X α) (c : ℝ) : SFormat X α where
  fmt := s.fmt
  score i := c * s.score i
  valid := s.valid.mul c
@[simp] theorem scale_fmt (s : SFormat X α) (c : ℝ) : (s.scale c).fmt = s.fmt := rfl
@[simp] theorem scale_score (s : SFormat X α) (c : ℝ) (i) :
    (s.scale c).score i = c * s.score i := rfl

end SFormat
end OAI.NumberTheory.Langlands.Tensor
