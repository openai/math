module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Spatter
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Spatter with channels

A Book object may be *packed* into channels at each grain,
via a family of projections satisfying a product universal property.
Then it also works simultaneously on any disjoint word, with channels
indexed by tuples. We use assignments defined even outside the word
(irrelevant variables) for simpler combinations.

Universality after any additive functor makes the tensor step easy.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
variable {α : Type} {D : α → Type}
variable {N : Ac.{0}} {X Y Z : N} {A B H : Finset α}

@[expose] public def Reads {T : Sort*} (H : Finset α) (f : (∀ j, D j) → T) : Prop :=
  ∀ ⦃x y⦄, (∀ j ∈ H, x j = y j) → f x = f y

public structure Covers (H : Finset α) (π : (∀ j, D j) → Mor X Y) : Prop where
  reads : Reads H π
  lift {M : Ac.{0}} (G : AF N M) {W : M} (f : (∀ j, D j) → Mor W (G Y)) :
    Reads H f → ∃ g, ∀ x, g ≫ₐ G.map (π x) = f x
  ext {M : Ac.{0}} (G : AF N M) {W : M} {f g : Mor W (G X)} :
    (∀ x, f ≫ₐ G.map (π x) = g ≫ₐ G.map (π x)) → f = g

namespace Covers

variable {p : (∀ j, D j) → Mor X Y} {q : (∀ j, D j) → Mor Y Z}

lemma seq [DecidableEq α] (u : Covers A p) (v : Covers B q) (c : CatWords A B H) :
    Covers H (fun x => p x ≫ₐ q x) := by
  let k (x y : ∀ j, D j) (j) := if j ∈ A then x j else y j
  have ka x y i (m : i ∈ A) : k x y i = x i := ite_eq_left m
  have kb x y i (m : i ∈ B) : k x y i = y i :=
    ite_eq_right (fun e => Finset.disjoint_left.mp c.disj e m)
  constructor
  · intro x y e
    change p x ≫ₐ q x = p y ≫ₐ q y
    rw [u.reads (fun i m => e i (c.left m)), v.reads (fun i m => e i (c.right m))]
  · intro _ G W f hf
    have hk ⦃x x' y y'⦄ (e : ∀ i ∈ A, x i = x' i) (d : ∀ i ∈ B, y i = y' i) :
        f (k x y) = f (k x' y') := by
      apply hf
      intro i m
      rw [← c.eq] at m
      rcases Finset.mem_union.mp m with l|r
      · rw [ka _ _ i l, ka _ _ i l, e i l]
      · rw [kb _ _ i r, kb _ _ i r, d i r]
    choose g hg using fun x => v.lift G (fun y => f (k x y))
      (fun _ _ d => hk (fun _ _ => rfl) d)
    have rg : Reads A g := fun x x' e => v.ext G (fun y => by
      rw [hg, hg, hk e (fun _ _ => rfl)])
    obtain ⟨h,hh⟩ := u.lift G g rg
    refine ⟨h, fun x => ?_⟩
    rw [G.map_seq, ← Mor.seq_assoc, hh, hg, show k x x = x by funext; simp [k]]
  · intro _ G W f g e
    apply u.ext G
    intro x
    apply v.ext G
    intro y
    rw [← u.reads (ka x y), ← v.reads (kb x y), Mor.seq_assoc, Mor.seq_assoc,
      ← G.map_seq, e]

lemma map (u : Covers A p) (F : AF N N) :
    Covers A (fun x => F.map (p x)) where
  reads := fun _ _ e => congrArg _ (u.reads e)
  lift G _ f := u.lift (F.seq G) f
  ext G := u.ext (F.seq G)

lemma tensor [DecidableEq α] [Tensor N] {W : N} {r : (∀ j, D j) → Mor Z W}
    (u : Covers A p) (v : Covers B r) (c : CatWords A B H) :
    Covers H (fun x => p x ⊗ₐ r x) := by
  rw [show (fun x => p x ⊗ₐ r x) = (fun x => p x ▷ₐ Z ≫ₐ Y ◁ₐ r x) from
    (funext (fun x => (wr_seq_wl (p x) (r x)).symm))]
  exact (u.map (tRight Z)).seq (v.map (tLeft Y)) c

lemma blank (d : ∀ j, D j) {a : Mor X Y} (h : a.IsIso) :
    Covers ∅ (fun _ : (∀ j, D j) => a) where
  reads := fun _ _ _ => rfl
  lift G _ f e := ⟨f d ≫ₐ (G.map_isIso h).iso.inv, fun x => by
    have r : (G.map_isIso h).iso.inv ≫ₐ G.map a = aid _ := (G.map_isIso h).iso.inv_hom
    rw [Mor.seq_assoc, r, Mor.seq_aid]
    exact e (by simp)⟩
  ext G _ _ _ e := (G.map_isIso h).cancel_right.mp (e d)

lemma proj (d : ∀ j, D j) (j : α) [Finite (D j)] (Y : N) :
    Covers {j} (fun x : (∀ j, D j) => bipro.proj (fun _ => Y) (x j)) := by
  classical
  constructor
  · exact fun x y e => congrArg (bipro.proj _) (e j (by simp))
  · intro _ G W f h
    refine ⟨bipro.lift (fun i => f (Function.update d j i)) ≫ₐ (G.biproIso _).inv, fun x => ?_⟩
    rw [Mor.seq_assoc, G.biproIso_inv_proj, bipro.lift_proj]
    exact h (by simp)
  · intro _ G W f g h
    apply (G.biproIso _).hom_isIso.cancel_right.mp
    apply bipro.ext_in
    intro i
    simp only [Mor.seq_assoc, G.biproIso_hom_proj]
    simpa only [Function.update_self] using h (Function.update d j i)

lemma single (d : ∀ j, D j) (j : α) [Finite (D j)]
    (π : D j → Mor X Y) (h : (bipro.lift π).IsIso) :
    Covers {j} (fun x : ∀ j, D j => π (x j)) := by
  classical
  simpa using (blank d h).seq (proj d j Y) (deg_cat (show _ = deg {j} by simp))

end Covers

open Spatter in
public theorem Spatter.covers [Tensor N] [DecidableEq α] [∀ j, Finite (D j)]
    {F : Finset α} {P Q : Book N α} (s : P.Strong F) (v : Q.Strong F)
    (d : ∀ j, D j) (π : ∀ j, D j → Mor (P.v {j}) (Q.v {j}))
    (u : ∀ j ∈ H, (bipro.lift (π j)).IsIso) (h : H ⊆ F) :
    Covers H (fun x : ∀ j, D j => Spatter.map P Q (fun j => π j (x j)) H) := by
  induction H using Finset.induction_on with
  | empty =>
    have r (x : ∀ j, D j) : map P Q (fun j => π j (x j)) ∅ = s.unit_iso.iso.inv ≫ₐ Q.unit :=
      s.unit_iso.cancel_left.mp ((unit _ s).trans (s.unit_iso.iso.hom_inv_seq _).symm)
    simp only [r]
    exact Covers.blank d (s.unit_iso.iso.inv_isIso.seq v.unit_iso)
  | @insert j H n ih =>
    have c : CatWords {j} H (insert j H) := ⟨by simpa using n, by simp⟩
    have l := Finset.mem_insert_self j H
    have i := s.mul_iso c h
    have r (x : ∀ j, D j) : map P Q (fun j => π j (x j)) (insert j H) =
        i.iso.inv ≫ₐ π j (x j) ⊗ₐ map P Q (fun j => π j (x j)) H ≫ₐ
          Q.mul {j} H (insert j H) := by
      apply i.cancel_left.mp
      rw [mul _ s v.toValid c h, single _ s v.toValid (h l)]
      exact (i.iso.hom_inv_seq _).symm
    simp only [r]
    have g := (Covers.single d j _ (u j l)).tensor
      (ih (fun k m => u k (c.right m)) (c.right.trans h)) c
    have g' := g.seq (Covers.blank d (v.mul_iso c h))
      (deg_cat (show _ = deg (insert j H) by simp))
    exact (Covers.blank d i.iso.inv_isIso).seq g' (deg_cat (by simp))

end

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
