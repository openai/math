module

public import OAI.NumberTheory.Langlands.GM.Cell
public import OAI.NumberTheory.Langlands.GM.Tri

/-!
# Triangular wing action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


namespace Shape

variable (s : Shape ι J) {g : (Matrix ι ι ℂ)ˣ}

lemma wing_pattern {r : Weight G → Prop} (hg : g ∈ wing r) {R : J → J → Prop}
    (ht : ∀ i j k, R i j → R j k → R i k)
    (h : ∀ i j, r (s.grade G i - s.grade G j) → R i j) :
    Pattern R (s.act g - 1) := by
  refine wing_induct (fun g => Pattern R (s.act g - 1)) ?_ ?_ g hg
  · have hh : aisle r ≤ (patternSpace R).comap s.daLinear := by
      refine aisle_le fun _ ha _ hx i j e => h i j ?_
      rw [hx.shift.da s i j e]
      exact ha
    intro X hx
    rw [act_uexp]
    exact Pattern.exp_one (hh hx) ht
  · intro a b ha hb
    rw [act_mul]
    exact ha.mul_one hb ht

lemma up_tri (hg : g ∈ UpWing G) :
    Pattern (fun i j => high (s.grade G j) < high (s.grade G i)) (s.act g - 1) :=
  s.wing_pattern hg (fun _ _ _ h h' => h'.trans h) fun i j hp => by simpa using hp.up

lemma down_tri (hg : g ∈ DownWing G) :
    Pattern (fun i j => high (s.grade G i) < high (s.grade G j)) (s.act g - 1) :=
  s.wing_pattern hg (fun _ _ _ => lt_trans) fun i j hp => by simpa using hp.up

end Shape

variable {g : (Matrix ι ι ℂ)ˣ}

lemma up_tri (hg : g ∈ UpWing G) :
    Pattern (fun i j => high (eps G j) < high (eps G i)) (g.val - 1) :=
  Shape.taut.up_tri hg

lemma down_tri (hg : g ∈ DownWing G) :
    Pattern (fun i j => high (eps G i) < high (eps G j)) (g.val - 1) :=
  Shape.taut.down_tri hg

lemma down_tri_neg (hg : g ∈ DownWing G) :
    Pattern (fun i j => -high (eps G j) < -high (eps G i)) (g.val - 1) :=
  (down_tri hg).mono fun _ _ => neg_lt_neg

lemma up_prefix (hg : g ∈ UpWing G) {s : Finset ι}
    (h : ∀ i j, Pos (eps G i - eps G j) → j ∈ s → i ∈ s) :
    Pattern (fun i j => j ∈ s → i ∈ s) g.val := by
  have hx : Pattern (fun i j => j ∈ s → i ∈ s) (g.val - 1) :=
    Shape.taut.wing_pattern hg (fun _ _ _ a b => a ∘ b) h
  exact hx.plus.mono fun i j => by rintro (rfl|e); exact id; exact e
