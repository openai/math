module

public import OAI.NumberTheory.Langlands.Spigot
public import Mathlib.Order.Filter.CountableInter

/-!
# Moving a spigot through a germ functor

The raw diagram lifting criterion. Assign "frames" transporting each
object to a sequence presentation. We need composition and addition of
arrows, tensor/braid/associator, and transfer of arrow equality to
eventual equality. Choice needn't be unique, so we use a relation.
Then a tower can be transported to eventual towers (and a hot spigot
to eventual hot spigots along a countably complete filter).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Spigot
open Filter
open scoped Ac

variable {B C : Ac.{0}} [Tensor B] [Tensor C]
variable {I : Type} {l : Filter I}

abbrev Arrows (X' Y' : I → C) := ∀ i, Mor (X' i) (Y' i)

structure Wake (l : Filter I) (B C : Ac.{0}) [Tensor B] [Tensor C] where
  View : B → (I → C) → Type
  obj : B → I → C
  see (X) : View X (obj X)
  mul {X X' Y Y'} : View X X' → View Y Y' → View (X ⊗ₒ Y) (fun i => X' i ⊗ₒ Y' i)
  Link {X X' Y Y'} : View X X' → View Y Y' → Mor X Y → Arrows X' Y' → Prop
  arrow {X X' Y Y'} (x : View X X') (y : View Y Y') (f : Mor X Y) :
    ∃ f', Link x y f f'
  eq {X X' Y Y'} {x : View X X'} {y : View Y Y'} {f f' g g'} :
    Link x y f f' → Link x y g g' → f = g → ∀ᶠ i in l, f' i = g' i
  ident {X X'} (x : View X X') : Link x x (aid _) (fun _ => aid _)
  zero {X X' Y Y'} (x : View X X') (y : View Y Y') : Link x y 0 (fun _ => 0)
  add {X X' Y Y'} {x : View X X'} {y : View Y Y'} {f f' g g'} :
    Link x y f f' → Link x y g g' → Link x y (f+g) (fun i => f' i + g' i)
  seq {X X' Y Y' Z Z'} {x : View X X'} {y : View Y Y'} {z : View Z Z'} {f f' g g'} :
    Link x y f f' → Link y z g g' → Link x z (f ≫ₐ g) (fun i => f' i ≫ₐ g' i)
  tens {X X' Y Y' Z Z' W W'}
    {x : View X X'} {y : View Y Y'} {z : View Z Z'} {w : View W W'} {f f' g g'} :
    Link x y f f' → Link z w g g' →
    Link (mul x z) (mul y w) (f ⊗ₐ g) (fun i => f' i ⊗ₐ g' i)
  braid {X X' Y Y'} (x : View X X') (y : View Y Y') :
    Link (mul x y) (mul y x) (tBraid ..).hom (fun _ => (tBraid ..).hom)
  assoc {X X' Y Y' Z Z'} (x : View X X') (y : View Y Y') (z : View Z Z') :
    Link (mul (mul x y) z) (mul x (mul y z)) (tAssoc ..).hom (fun _ => (tAssoc ..).hom)

namespace Wake
open bip
variable (t : Wake l B C)
variable {X Y Z : B} {X' Y' Z' : I → C}

private theorem iso_iff {D : Ac} {X Y Z : D} (p : Mor X Y) (q : Mor X Z) :
    (lift p q).IsIso ↔ ∃ a b,
      p ≫ₐ a + q ≫ₐ b = aid X ∧
      a ≫ₐ p = aid Y ∧ a ≫ₐ q = 0 ∧ b ≫ₐ p = 0 ∧ b ≫ₐ q = aid Z := by
  constructor
  · rintro ⟨f, lf, fl⟩
    obtain ⟨a, b, rfl⟩ : ∃ a b, f = desc a b := by
      exact ⟨inl ≫ₐ f, inr ≫ₐ f, by apply ext_out <;> simp⟩
    rw [lift_desc] at lf
    refine ⟨a, b, lf, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun z => (inl ≫ₐ z) ≫ₐ fst) fl
    · simpa using congrArg (fun z => (inl ≫ₐ z) ≫ₐ snd) fl
    · simpa using congrArg (fun z => (inr ≫ₐ z) ≫ₐ fst) fl
    · simpa using congrArg (fun z => (inr ≫ₐ z) ≫ₐ snd) fl
  · rintro ⟨a, b, h, ap, aq, bp, bq⟩
    refine ⟨desc a b, by rw [lift_desc, h], ?_⟩
    apply ext_out <;> apply ext_in <;> simp [ap, aq, bp, bq]

private theorem split {x : t.View X X'} {y : t.View Y Y'} {z : t.View Z Z'}
    {p q p' q'} (hp : t.Link x y p p') (hq : t.Link x z q q')
    (h : (lift p q).IsIso) : ∀ᶠ i in l, (lift (p' i) (q' i)).IsIso := by
  obtain ⟨a, b, h, ap, aq, bp, bq⟩ := (iso_iff ..).mp h
  obtain ⟨a', ha⟩ := t.arrow y x a
  obtain ⟨b', hb⟩ := t.arrow z x b
  filter_upwards [
    t.eq (t.add (t.seq hp ha) (t.seq hq hb)) (t.ident _) h,
    t.eq (t.seq ha hp) (t.ident _) ap,
    t.eq (t.seq ha hq) (t.zero ..) aq,
    t.eq (t.seq hb hp) (t.zero ..) bp,
    t.eq (t.seq hb hq) (t.ident _) bq] with i h1 h2 h3 h4 h5
  exact (iso_iff ..).mpr ⟨a' i, b' i, h1, h2, h3, h4, h5⟩

variable (y : t.View Y Y')

abbrev run (v : Spigot Y) (i) : Spigot (Y' i) where
  carrier := t.obj v.carrier i
  val := (t.arrow (t.see _) (t.mul y (t.see _)) v.val).choose i

private theorem run_val (v : Spigot Y) :
    t.Link (t.see _) (t.mul y (t.see _)) v.val (fun i => (t.run y v i).val) :=
  (t.arrow _ _ _).choose_spec

private theorem tower {v w : Spigot Y} {n} {p} (h : Tower v n w p) :
    ∃ p', t.Link (t.see _) (t.see _) p p' ∧
      ∀ᶠ i in l, Tower (t.run y v i) n (t.run y w i) (p' i) := by
  induction h with
  | leaf => exact ⟨_, t.ident _, Eventually.of_forall (fun _ => .leaf)⟩
  | @fork n child top π p q _ split left right ih =>
    obtain ⟨π', hπ, πt⟩ := ih
    obtain ⟨p', hp⟩ := t.arrow (t.see _) (t.see _) p
    obtain ⟨q', hq⟩ := t.arrow (t.see _) (t.mul (t.see _) y) q
    have it := t.ident y
    have v' := t.run_val y v
    have c' := t.run_val y child
    have t' := t.run_val y top
    have l' := t.eq (t.seq t' (t.tens it hp))
      (t.add (t.seq hp v') (t.seq hq (t.seq (t.tens hπ it) (t.braid ..)))) left
    have r' := t.eq (t.seq t' (t.tens it hq))
      (t.seq hq (t.seq (t.tens c' it) (t.assoc ..))) right
    refine ⟨p', hp, ?_⟩
    filter_upwards [πt, t.split hp hq split, l', r'] with i ht hs hl hr
    exact Tower.fork ht hs hl hr

theorem hot [CountableInterFilter l] {v : Spigot Y} (h : v.Hot) :
    ∀ᶠ i in l, (t.run y v i).Hot := by
  obtain ⟨u, rfl, h⟩ := h
  have ht : ∀ᶠ i in l, ∀ j, ∃ p,
      Tower (t.run y (u (j+1)) i) (height j) (t.run y (u j) i) p := by
    rw [eventually_countable_forall]
    intro j
    obtain ⟨p, hp⟩ := h j
    obtain ⟨p', _, hp'⟩ := t.tower y hp
    exact hp'.mono fun i hi => ⟨p' i, hi⟩
  exact ht.mono fun i hi => ⟨fun j => t.run y (u j) i, rfl, hi⟩

end Wake
end OAI.NumberTheory.Langlands.Spigot
