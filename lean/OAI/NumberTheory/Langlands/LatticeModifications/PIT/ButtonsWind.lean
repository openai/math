module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Press
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Algebra of pressing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Stamping
open Supply Mirror RotorSet
open scoped Ac
variable {N : Ac.{0}} [Tensor N] {r : Graded N Grade} {α : Type}
variable {A B : Tokens} {C D X Y Z : N}

section

variable (r)

lemma unit_l (A : Tokens) :
    r.book.unit ▷ₐ _ ≫ₐ r.book.mul ∅ A A = (tLUnit _).hom := by
  have h (d : Grade) (e : 0 = d) :
      castArrow rfl (congrArg r.v e) r.unit.hom ▷ₐ _ ≫ₐ
          r.mul (show d + deg A = deg A by cases e; exact zero_add _) =
        (tLUnit _).hom := by
    cases e; exact r.lunit _
  simp only [Graded.book, dite_eq_left (show deg ∅ + deg A = deg A by simp)]
  exact h _ deg_empty.symm

lemma unit_r (A : Tokens) :
    _ ◁ₐ r.book.unit ≫ₐ r.book.mul A ∅ A = (tRUnit _).hom := by
  have h (d : Grade) (e : 0 = d) :
      _ ◁ₐ castArrow rfl (congrArg r.v e) r.unit.hom ≫ₐ
          r.mul (show deg A + d = deg A by cases e; exact add_zero _) =
        (tRUnit _).hom := by
    cases e; exact r.runit _
  simp only [Graded.book, dite_eq_left (show deg A + deg ∅ = deg A by simp)]
  exact h _ deg_empty.symm

end

abbrev Belt (r : Graded N Grade) (C : N) (A : Tokens) := Mor C (r.v (deg A) ⊗ₒ C)

lemma wrap_still (f : Belt r X A) (Y : N) :
    wrap f (still r Y) A = pad f Y := by
  -- Open one split unit on the right.
  refine Eq.trans (b :=
      pad f Y ≫ₐ
        ((tRUnit _).inv ≫ₐ (_ ◁ₐ r.book.unit ≫ₐ r.book.mul A ∅ A)) ▷ₐ _) ?_ ?_
  · unfold wrap Palet.swim Palet.plug still pad
    strings!
  · erw [unit_r r A]; strings!

lemma still_wrap (f : Belt r X A) (Y : N) :
    wrap (still r Y) f A = Mixer.last f Y := by
  refine Eq.trans (b :=
      Mixer.last f Y ≫ₐ
        ((tLUnit _).inv ≫ₐ (r.book.unit ▷ₐ _ ≫ₐ r.book.mul ∅ A A)) ▷ₐ _) ?_ ?_
  · unfold wrap Palet.swim Palet.plug still Mixer.last pad carry
    strings!
  · erw [unit_l r A]; strings!

lemma pad_still (r : Graded N Grade) (X Y : N) :
    pad (still r X) Y = still r (X ⊗ₒ Y) := by
  unfold pad still; strings

lemma carryStill (r : Graded N Grade) (u : Mor X (C ⊗ₒ Y)) :
    Carries u (still r X) (pad (still r C) Y) := by
  unfold Carries pad still; strings

lemma carryWrap {f : Belt r X A} {f' : Belt r Y A}
    {u : Mor X Y} (h : Carries u f f') (g : Belt r Z B) (D : Tokens) :
    Carries (u ▷ₐ Z) (wrap f g D) (wrap f' g D) := by
  unfold Carries wrap Palet.swim Palet.plug
  erw [← Mor.seq_assoc, ← tMap_seq, h]
  strings!

lemma carryLastWrap (f : Belt r X A) (g : Belt r Y B) (D : Tokens) (Z : N) :
    Carries (tAssoc Z _ _).hom
      (wrap (Mixer.last f Z) g D)
      (Mixer.last (wrap f g D) Z) := by
  unfold Carries wrap Palet.swim Palet.plug Mixer.last pad carry; strings!

def swap (X Y Z : N) : IsoA ((X ⊗ₒ Y) ⊗ₒ Z) ((X ⊗ₒ Z) ⊗ₒ Y) :=
  (tAssoc ..).trans ((IsoA.tensor (.refl _) (tBraid ..)).trans (tAssoc ..).symm)

lemma carryPadWrap (f : Belt r X A) (g : Belt r Z B) (D : Tokens) (Y : N) :
    Carries (swap ..).hom
      (wrap (pad f Y) g D)
      (pad (wrap f g D) Y) := by
  unfold Carries swap wrap Palet.swim Palet.plug pad; strings!

lemma carrySwap (f : Belt r Y A) (X Z : N) :
    Carries (swap ..).hom
      (pad (Mixer.last f X) Z)
      (Mixer.last f (X ⊗ₒ Z)) := by
  unfold Carries swap Mixer.last pad carry; strings!

lemma carryRoot (f : Belt r X A) :
    Carries (tLUnit _).inv f (Mixer.last f (tUnit _)) := by
  unfold Carries Mixer.last pad carry; strings!

abbrev Rest (X : N) := ∀ (C Y : N), IsoA X (C ⊗ₒ Y) → Prop

inductive Shine (p : ButtonPass r) (R : Rest X) :
    ℕ → (A : Tokens) → Belt r X A → Prop
  | idle : Shine p R 0 ∅ (still r X)
  | turn {n A f C} (v : r.Mover A) (e : IsoA X (C ⊗ₒ v.carrier)) :
    p.Wreath n A v → Carries e.hom f (Mixer.last v.val C) →
    R C v.carrier e →
    Shine p R n A f

variable {p : ButtonPass r} {R : Rest X} {n : ℕ} {f : Belt r X A}

lemma Shine.split (h : Shine p R n A f) (hne : n ≠ 0) :
    ∃ v, p.Wreath n A v ∧ ∃ C e,
      Carries e.hom f (Mixer.last v.val C) ∧ R C v.carrier e := by
  cases h with
  | idle => contradiction
  | turn v e m t u => exact ⟨v,m,_,e,t,u⟩

lemma Shine.pad (h : Shine p R n A f) {D : Tokens}
    (cat : CatWords A ∅ D) (S : Rest (X ⊗ₒ Z))
    (lift : ∀ C Y e, R C Y e → S _ Y ((e.tensor (.refl _)).trans (swap ..))) :
    Shine p S n D (wrap f (still r Z) D) := by
  obtain rfl : A = D := by simpa using cat.eq
  rw [wrap_still]
  cases h with
  | idle => rw [pad_still]; exact .idle
  | turn v e m t u =>
    exact .turn v _ m ((t.tensor (aid Z)).seq (carrySwap _ _ _)) (lift _ _ _ u)

lemma Shine.spark (h : Shine p R n A f) {D : Tokens} {v : r.Mover B} (ok : p B v)
    (cat : CatWords A B D) (S : Rest (X ⊗ₒ v.carrier)) (fresh : S X _ (.refl _))
    (lift : ∀ C Y e, R C Y e → S C _ ((e.tensor (.refl _)).trans (tAssoc ..))) :
    Shine p S (n+1) D (wrap f v.val D) := by
  cases h with
  | idle =>
    obtain rfl : B = D := by simpa using cat.eq
    rw [still_wrap]
    exact .turn v (.refl _) (.atom ok) (carries_aid _) fresh
  | turn old e m t u =>
    refine .turn _ _ (.pair cat m (.atom ok)) ?_ (lift _ _ _ u)
    exact (carryWrap t v.val D).seq (carryLastWrap ..)

def rest {B : α → Tokens} (x : Turns r B) (j : α) : Rest x.C :=
  fun _ Y e => ∀ i, i ≠ j → ∃ f, Carries e.hom (x.send i) (pad f Y)

variable {j : α} {s : Aim α}

lemma shine_jewel {v : r.Mover A} (u : clear s)
    (ok : s j = true → p A v) :
    Shine p (rest (jewel v s) j) (inc s j) (pay A (s j)) ((jewel v s).send j) := by
  change Shine p _ (s j).toNat (pay A (s j)) (arrow v (s j))
  cases h : s j with
  | false => exact .idle
  | true =>
    refine .turn v (tLUnit _).symm (.atom (ok h)) (carryRoot _) ?_
    intro i hij
    have off : s i = false := (u i j hij).resolve_right (by simp [h])
    change ∃ f : Belt r _ (pay A (s i)),
      Carries (tLUnit _).inv (arrow v (s i)) (pad f v.carrier)
    rw [off]
    exact ⟨_, carryStill ..⟩

lemma shine_add {B D : α → Tokens} {x : Turns r B} {v : r.Mover A}
    (old : Shine p (rest x j) n (B j) (x.send j)) (u : clear s)
    (ok : s j = true → p A v)
    (cat : ∀ i, CatWords (B i) (pay A (s i)) (D i)) :
    Shine p (rest (add x v s D) j)
      (n + inc s j) (D j) ((add x v s D).send j) := by
  change Shine p _ (n + (s j).toNat) _ (wrap (x.send j) (arrow v (s j)) (D j))
  cases h : s j with
  | false =>
    have c := cat j
    rw [h] at c
    refine old.pad c _ ?_
    intro _ Y e foc i hij
    obtain ⟨g, t⟩ := foc i hij
    exact ⟨_, (carryWrap t (arrow v _) _).seq (carryPadWrap ..)⟩
  | true =>
    have eq (i) (hij : i ≠ j) :
        D i = B i ∧ s i = false := by
      have a : s i = false := (u i j hij).resolve_right (by simp [h])
      exact ⟨by rw [← (cat i).eq, a]; simp [pay], a⟩
    have c := cat j
    rw [h] at c
    refine old.spark (ok h) c _ ?_ ?_
    · intro i hij
      change ∃ g : Belt r _ (D i), Carries (aid _)
        (wrap (x.send i) (arrow v (s i)) (D i)) (pad g _)
      rw [(eq i hij).1, (eq i hij).2, arrow]
      erw [wrap_still]
      exact ⟨_, carries_aid _⟩
    · intro _ Y e foc i hij
      obtain ⟨g,t⟩ := foc i hij
      change ∃ f : Belt r _ (D i), Carries (e.hom ▷ₐ v.carrier ≫ₐ (tAssoc ..).hom)
        (wrap (x.send i) (arrow v (s i)) (D i)) (pad f _)
      rw [(eq i hij).1, (eq i hij).2, arrow]
      erw [wrap_still]
      exact ⟨_, (t.tensor (aid _)).seq (carries_assoc ..)⟩

end Stamping

open Stamping Mirror Supply
open scoped Ac
variable {N : Ac.{0}} [Tensor N] {r : Graded N Grade} {α : Type}
variable {p : Stamping.Ticket r α} {m : α → ℕ} {B : α → Tokens} {x : Turns r B}
variable {rank : N → ℝ}

namespace Pressed

lemma shine (h : Pressed p m x) (j) (q : ButtonPass r)
    (ok : ∀ s A v, p s A v → s j = true → q A v) :
    Shine q (rest x j) (m j) (B j) (x.send j) := by
  induction h with
  | idle => exact .idle
  | jewel u k => exact shine_jewel u (ok _ _ _ k)
  | add _ u k cat ih => exact shine_add ih u (ok _ _ _ k) cat

lemma carrier (h : Pressed p m x)
    (tensor : ∀ X Y, rank (X ⊗ₒ Y) = rank X * rank Y)
    (unit : rank (tUnit N) = 1)
    (one : ∀ s A v, p s A v → rank v.carrier = 1) :
    rank x.C = 1 := by
  induction h with
  | idle => exact unit
  | jewel _ k => exact one _ _ _ k
  | add _ _ k _ ih => simpa [Stamping.add, tensor, ih] using one _ _ _ k

private lemma wreath_rank (tensor : ∀ X Y, rank (X ⊗ₒ Y) = rank X * rank Y)
    (q : ButtonPass r) (one : ∀ A v, q A v → rank v.carrier = 1)
    {n A} {v : Spigot (r.book.v A)} (h : r.book.Twisted q n A v) : rank v.carrier = 1 := by
  induction h with
  | atom k => exact one _ _ k
  | pair _ _ _ i j => simp [Spigot.twine, tensor, i, j]

theorem runs_each (h : Pressed p m x) (q : α → ButtonPass r) (pos : ∀ j, 0 < m j)
    (tensor : ∀ X Y, rank (X ⊗ₒ Y) = rank X * rank Y) (unit : rank (tUnit N) = 1)
    (one : ∀ s A v, p s A v → rank v.carrier = 1)
    (ok : ∀ j s A v, p s A v → s j = true → q j A v) :
    ∃ v, x.Runs rank v ∧ ∀ j, (q j).Wreath (m j) (B j) (v j) := by
  let q' (j) : ButtonPass r := fun A v => q j A v ∧ rank v.carrier = 1
  have per (j : α) :=
    (h.shine j (q' j) fun _ _ _ k e => ⟨ok j _ _ _ k e, one _ _ _ k⟩).split (pos j).ne'
  choose v t u using per
  exact ⟨v, ⟨h.carrier tensor unit one,
    fun j => wreath_rank tensor (q' j) (fun _ _ k => k.2) (t j), u⟩,
    fun j => (t j).mono fun _ _ k => k.1⟩

theorem runs {q : ButtonPass r} (h : Pressed (fun _ => q) m x)
    (pos : ∀ j, 0 < m j) (tensor : ∀ X Y, rank (X ⊗ₒ Y) = rank X * rank Y)
    (unit : rank (tUnit N) = 1) (one : ∀ A v, q A v → rank v.carrier = 1) :
    ∃ v, x.Runs rank v ∧ ∀ j, q.Wreath (m j) (B j) (v j) :=
  h.runs_each _ pos tensor unit (fun _ => one) fun _ _ _ _ k _ => k

end Pressed
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
