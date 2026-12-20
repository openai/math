module

public import OAI.NumberTheory.RankCircuits.Frost.Mark

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open NumberField

/-- K-linear marking. -/
structure Shade (P : Setup K S) extends Mark P K where
  smul {α : Type} {x : Desk P α} {f} : check x f → ∀ c : K, check x (fun a => c * f a)

/-- Mark on integer-valued signals invariant under multiplying by any nonzero
algebraic integer of the field. -/
structure Dye (P : Setup K S) extends Mark P (𝓞 K) where
  mul {α : Type} {x : Desk P α} {f} {c : 𝓞 K} (hc : c ≠ 0) :
    check x (fun a => c * f a) ↔ check x f

section
variable {x : Desk P α}

/-- Presenting a field signal by clearing denominators. -/
def Clears (f : α → K) (d : 𝓞 K) (g : α → 𝓞 K) :=
  d ≠ 0 ∧ ∀ i, g i = (d : K) * f i


open Classical in
def recast (d : 𝓞 K) (v : K) : 𝓞 K :=
  if h : ∃ u : 𝓞 K, (u : K) = (d : K)*v then h.choose else 0

omit [NumberField K] in
lemma recast_some {d : 𝓞 K} {v : K} (h : ∃ u : 𝓞 K, (u : K) = (d : K)*v) :
    (recast d v : K) = (d : K)*v := by
  rw [recast, dite_eq_left h]; exact h.choose_spec

lemma exists_recast [Finite α] (f : α → K) :
    ∃ d, Clears f d (recast d ∘ f) := by
  obtain ⟨⟨d,hd⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) f
  exact ⟨d,nonZeroDivisors.ne_zero hd,fun i => recast_some (h i)⟩

lemma exists_recast₂ [Finite α] [Finite β] (f : α → K) (g : β → K) :
    ∃ d, Clears f d (recast d ∘ f) ∧ Clears g d (recast d ∘ g) := by
  obtain ⟨d,hd,h⟩ := exists_recast (Sum.elim f g)
  exact ⟨d,⟨hd,fun i => h (.inl i)⟩,hd,fun i => h (.inr i)⟩

lemma clears_one (g : α → 𝓞 K) : Clears (fun a => (g a : K)) 1 g :=
  ⟨one_ne_zero, by simp⟩

end

namespace Dye

variable (m : Dye P)

/-- The rationalized predicate. -/
def Pass (x : Desk P α) (f : α → K) :=
  ∃ d g, Clears f d g ∧ m.check x g

variable {x : Desk P α} {f g : α → K}

lemma pass_iff {d} {h : α → 𝓞 K} (c : Clears f d h) :
    m.Pass x f ↔ m.check x h := by
  refine ⟨?_,fun a => ⟨_,_,c,a⟩⟩
  rintro ⟨e,k,C,H⟩
  have eq : (fun a => e*h a) = fun a => d*k a := by
    ext a; simp [c.2,C.2,mul_left_comm]
  rw [← m.mul C.1, eq]
  exact (m.mul c.1).mpr H

lemma pass_zero : m.Pass x 0 :=
  ⟨1,0,clears_one _,m.zero⟩

lemma pass_mul (p : m.Pass x f) (c : K) :
    m.Pass x (fun a => c*f a) := by
  by_cases hc : c = 0
  · subst c
    simpa [Pi.zero_def] using (m.pass_zero (x := x))
  obtain ⟨e,he,E⟩ := exists_recast (fun _ : Unit => c)
  have hC : (recast e c : K) = (e : K) * c := E ()
  have ne : recast e c ≠ 0 := by
    intro h
    rw [h] at hC
    simp [hc,he] at hC
  obtain ⟨d,F,D,H⟩ := p
  refine ⟨e*d,_,⟨mul_ne_zero he D.1,?_⟩,(m.mul ne).mpr H⟩
  intro i
  simp [D.2,hC]; ring

def shade : Shade P where
  check := m.Pass
  zero := m.pass_zero
  sub {α} {x} {f} {g} p q := by
    have := x.finite
    obtain ⟨d,c₁,c₂⟩ := exists_recast₂ f g
    refine ⟨d,_,⟨c₁.1,?_⟩,m.sub ((m.pass_iff c₁).mp p) ((m.pass_iff c₂).mp q)⟩
    intro i
    rw [Pi.sub_apply, Pi.sub_apply, mul_sub, ← c₁.2 i, ← c₂.2 i]; rfl
  carry {α} {β} {x} {y} {f} {g} p h := by
    have := x.finite; have := y.finite
    obtain ⟨d,c₁,c₂⟩ := exists_recast₂ f g
    exact ⟨_,_,c₂,m.carry ((m.pass_iff c₁).mp p) (h.comp _)⟩
  vanish {α} {x} {f} h := by
    have := x.finite
    obtain ⟨_,c⟩ := exists_recast f
    exact ⟨_,_,c,m.vanish (h.comp _)⟩
  smul := m.pass_mul

lemma shade_iff (f : α → 𝓞 K) :
    m.shade.check x (fun a => (f a : K)) ↔ m.check x f :=
  m.pass_iff (clears_one f)

end Dye

end OAI.NumberTheory.RankCircuits.Frost
