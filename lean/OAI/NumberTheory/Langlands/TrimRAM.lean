module

public import Mathlib.Order.Hom.BoundedLattice

/-!
# Rectangle tests

For mixed arrows as in Paper 4, trim; here we work directly with tests,
proving a calculus that does not require bundled mixed-arrow groups.
Test: an arrow sends `A × B` inside `C`. Use opposite lattices as needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- Rectangle tests for a mixed arrow. -/
structure RAM (A B C : Type*) [Lattice A] [BoundedOrder A]
    [Lattice B] [BoundedOrder B] [Lattice C] [BoundedOrder C] where
  /-- The rectangle test: product of a and b lands inside c. -/
  rel (a : A) (b : B) (c : C) : Prop
  mono {a b c a' b' c'} : rel a b c → a' ≤ a → b' ≤ b → c ≤ c' → rel a' b' c'
  bot_left (b c) : rel ⊥ b c
  bot_right (a c) : rel a ⊥ c
  top (a b) : rel a b ⊤
  sup_left {a a' b c} : rel a b c → rel a' b c → rel (a ⊔ a') b c
  sup_right {a b b' c} : rel a b c → rel a b' c → rel a (b ⊔ b') c
  inf {a b c c'} : rel a b c → rel a b c' → rel a b (c ⊓ c')

namespace RAM
attribute [simp] bot_left bot_right top

variable {A B C : Type*}
  [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B] [Lattice C] [BoundedOrder C]
  (R : RAM A B C)

lemma left {a a' b c} (h : R.rel a b c) (ha : a' ≤ a) : R.rel a' b c :=
  R.mono h ha le_rfl le_rfl

lemma right {a b b' c} (h : R.rel a b c) (hb : b' ≤ b) : R.rel a b' c :=
  R.mono h le_rfl hb le_rfl

lemma out {a b c c'} (h : R.rel a b c) (hc : c ≤ c') : R.rel a b c' :=
  R.mono h le_rfl le_rfl hc

@[simp] lemma sup_left_iff (a a' b c) : R.rel (a ⊔ a') b c ↔ R.rel a b c ∧ R.rel a' b c :=
  ⟨fun h => ⟨R.left h le_sup_left, R.left h le_sup_right⟩, fun h => R.sup_left h.1 h.2⟩

@[simp] lemma sup_right_iff (a b b' c) : R.rel a (b ⊔ b') c ↔ R.rel a b c ∧ R.rel a b' c :=
  ⟨fun h => ⟨R.right h le_sup_left, R.right h le_sup_right⟩, fun h => R.sup_right h.1 h.2⟩

@[simp] lemma inf_iff (a b c c') : R.rel a b (c ⊓ c') ↔ R.rel a b c ∧ R.rel a b c' :=
  ⟨fun h => ⟨R.out h inf_le_left, R.out h inf_le_right⟩, fun h => R.inf h.1 h.2⟩

/-- Swap inputs. -/
def swap : RAM B A C where
  rel b a c := R.rel a b c
  mono h hb ha hc := R.mono h ha hb hc
  bot_left := R.bot_right
  bot_right := R.bot_left
  top b a := R.top a b
  sup_left := R.sup_right
  sup_right := R.sup_left
  inf := R.inf

@[simp] lemma rel_swap (b a c) : R.swap.rel b a c ↔ R.rel a b c := Iff.rfl

/-- Balance of scalars, parametrized by the two push operations and a pull. -/
structure Balanced (f : A → A) (g : B → B) (h : C → C) : Prop where
  left (a b c) : R.rel (f a) b c ↔ R.rel a b (h c)
  right (a b c) : R.rel a (g b) c ↔ R.rel a b (h c)

variable {A' B' C' : Type*}
  [Lattice A'] [BoundedOrder A'] [Lattice B'] [BoundedOrder B'] [Lattice C'] [BoundedOrder C']

section Restrict
variable (f : SupHom A' A) (g : SupHom B' B) (h : InfHom C' C)

/-- Restrict along maps of lattices, e.g. to intervals. -/
def restrict (h₁ : R.rel (f ⊥) (g ⊤) (h ⊥)) (h₂ : R.rel (f ⊤) (g ⊥) (h ⊥))
    (h₃ : R.rel (f ⊤) (g ⊤) (h ⊤)) : RAM A' B' C' where
  rel a b c := R.rel (f a) (g b) (h c)
  mono hr ha hb hc :=
    R.mono hr (OrderHomClass.mono f ha) (OrderHomClass.mono g hb) (OrderHomClass.mono h hc)
  bot_left _ _ := R.mono h₁ le_rfl (OrderHomClass.mono g le_top) (OrderHomClass.mono h bot_le)
  bot_right _ _ := R.mono h₂ (OrderHomClass.mono f le_top) le_rfl (OrderHomClass.mono h bot_le)
  top _ _ := R.mono h₃ (OrderHomClass.mono f le_top) (OrderHomClass.mono g le_top) le_rfl
  sup_left hx hy := by rw [map_sup]; exact R.sup_left hx hy
  sup_right hx hy := by rw [map_sup]; exact R.sup_right hx hy
  inf hx hy := by rw [map_inf]; exact R.inf hx hy

end Restrict

section Map
variable (f : BoundedLatticeHom A A') (g : BoundedLatticeHom B B') (h : BoundedLatticeHom C C')

/-- Image along bounded lattice maps. No surjectivity needed.
The rectangle iff existence after trim (see `rel_map_iff`) replaces
the zero-test formulation of Lemma trim:test.
-/
def map : RAM A' B' C' where
  rel x y z := ∃ a b c, x ≤ f a ∧ y ≤ g b ∧ h c ≤ z ∧ R.rel a b c
  mono := by
    rintro _ _ _ _ _ _ ⟨a, b, c, ha, hb, hc, r⟩ h₁ h₂ h₃
    exact ⟨a, b, c, h₁.trans ha, h₂.trans hb, hc.trans h₃, r⟩
  bot_left _ _ := ⟨⊥, ⊤, ⊥, by simp⟩
  bot_right _ _ := ⟨⊤, ⊥, ⊥, by simp⟩
  top _ _ := ⟨⊤, ⊤, ⊤, by simp⟩
  sup_left := by
    rintro _ _ _ _ ⟨a, b, c, ha, hb, hc, r⟩ ⟨a', b', c', ha', hb', hc', r'⟩
    refine ⟨a ⊔ a', b ⊓ b', c ⊔ c', ?_⟩
    rw [map_sup, map_inf, map_sup]
    exact ⟨sup_le_sup ha ha', le_inf hb hb', sup_le hc hc', R.sup_left
      (R.mono r le_rfl inf_le_left le_sup_left) (R.mono r' le_rfl inf_le_right le_sup_right)⟩
  sup_right := by
    rintro _ _ _ _ ⟨a, b, c, ha, hb, hc, r⟩ ⟨a', b', c', ha', hb', hc', r'⟩
    refine ⟨a ⊓ a', b ⊔ b', c ⊔ c', ?_⟩
    rw [map_inf, map_sup, map_sup]
    exact ⟨le_inf ha ha', sup_le_sup hb hb', sup_le hc hc', R.sup_right
      (R.mono r inf_le_left le_rfl le_sup_left) (R.mono r' inf_le_right le_rfl le_sup_right)⟩
  inf := by
    rintro _ _ _ _ ⟨a, b, c, ha, hb, hc, r⟩ ⟨a', b', c', ha', hb', hc', r'⟩
    refine ⟨a ⊓ a', b ⊓ b', c ⊓ c', ?_⟩
    rw [map_inf, map_inf, map_inf]
    exact ⟨le_inf ha ha', le_inf hb hb', inf_le_inf hc hc', R.inf
      (R.mono r inf_le_left inf_le_left le_rfl) (R.mono r' inf_le_right inf_le_right le_rfl)⟩

lemma map_rel {a b c} (r : R.rel a b c) : (R.map f g h).rel (f a) (g b) (h c) :=
  ⟨a, b, c, le_rfl, le_rfl, le_rfl, r⟩

lemma rel_map_iff (a b c) : (R.map f g h).rel (f a) (g b) (h c) ↔
    ∃ a' b' c', a' ≤ a ∧ b' ≤ b ∧ c ≤ c' ∧
      f a' = f a ∧ g b' = g b ∧ h c' = h c ∧ R.rel a' b' c' := by
  constructor
  · rintro ⟨s, t, u, hs, ht, hu, r⟩
    refine ⟨a ⊓ s, b ⊓ t, c ⊔ u, inf_le_left, inf_le_left, le_sup_left, ?_⟩
    rw [map_inf, map_inf, map_sup]
    exact ⟨inf_eq_left.2 hs, inf_eq_left.2 ht, sup_eq_left.2 hu,
      R.mono r inf_le_right inf_le_right le_sup_right⟩
  · rintro ⟨_, _, _, _, _, _, ha, hb, hc, r⟩
    rw [← ha, ← hb, ← hc]
    exact R.map_rel _ _ _ r

end Map

universe u v w

/-- Keep coordinates separately. -/
def pi {I : Type*} {X : I → Type u} {Y : I → Type v} {Z : I → Type w}
    [∀ i, Lattice (X i)] [∀ i, Lattice (Y i)] [∀ i, Lattice (Z i)]
    [∀ i, BoundedOrder (X i)] [∀ i, BoundedOrder (Y i)] [∀ i, BoundedOrder (Z i)]
    (P : ∀ i, RAM (X i) (Y i) (Z i)) :
    RAM ((i : I) → X i) ((i : I) → Y i) ((i : I) → Z i) where
  rel a b c := ∀ i, (P i).rel (a i) (b i) (c i)
  mono h hx hy hz i := (P i).mono (h i) (hx i) (hy i) (hz i)
  bot_left _ _ i := (P i).bot_left _ _
  bot_right _ _ i := (P i).bot_right _ _
  top _ _ i := (P i).top _ _
  sup_left h k i := (P i).sup_left (h i) (k i)
  sup_right h k i := (P i).sup_right (h i) (k i)
  inf h k i := (P i).inf (h i) (k i)

end RAM
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.RAM

variable {A B C : Type*}
  [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B] [Lattice C] [BoundedOrder C]
  {A' B' C' : Type*}
  [Lattice A'] [BoundedOrder A'] [Lattice B'] [BoundedOrder B'] [Lattice C'] [BoundedOrder C']
  {R S : RAM A B C}

@[ext] theorem ext (h : ∀ a b c, R.rel a b c ↔ S.rel a b c) : R = S := by
  cases R; cases S
  congr
  funext a b c
  exact propext (h a b c)

variable (R) (e : A ≃o A') (f : B ≃o B') (g : C ≃o C')

def congr : RAM A' B' C' where
  rel a b c := R.rel (e.symm a) (f.symm b) (g.symm c)
  mono h ha hb hc := R.mono h (e.symm.monotone ha) (f.symm.monotone hb) (g.symm.monotone hc)
  bot_left _ _ := by simp
  bot_right _ _ := by simp
  top _ _ := by simp
  sup_left h h' := by rw [map_sup]; exact R.sup_left h h'
  sup_right h h' := by rw [map_sup]; exact R.sup_right h h'
  inf h h' := by rw [map_inf]; exact R.inf h h'

theorem congr_rel (a b c) :
    (R.congr e f g).rel (e a) (f b) (g c) ↔ R.rel a b c := by simp [congr]

end OAI.NumberTheory.Langlands.RAM
