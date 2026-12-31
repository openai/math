module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Threaded

/-!
# From active links to compatibility of associators

A Move across F between right actions is a natural iso `app : (F x)*a ≅ F(x*a)`.
Compare y and F x via p : y → F x. Then p induces a comparison on
acting by a (see `lift`). "Turns" at such comparisons are commuting squares.

The target `Cross` is compatibility of app with assoc at x,a,b. Provided
p is an iso this follows by showing the associators themselves turn.
Under unitality and coherence this already holds at a = unit. Here is
a criterion for extension to all a:

* We have links between arrows `f : x*a → x*a'` and `g : y*a → y*a'`;
  linked arrows turn.
* Links are stable by whiskering (act again by b, re-associating).
* Right components of links starting at unit jointly generate at every a'.
  More precisely, additively generate identity by precomposing them.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale.Cross
open scoped Ac

variable {A C D : Ac} [Tensor A]
  {s : ActionA C A} {t : ActionA D A} {F : AF C D}
  {v : s.Move t F}
  {x : C} {y : D} {p : Mor y (F x)} {a a' : A}

def back (f : Mor (s x a) (s x a')) (b) : Mor (s x (a ⊗ₒ b)) (s x (a' ⊗ₒ b)) :=
  (s.assoc ..).inv ≫ₐ s.map f (aid b) ≫ₐ (s.assoc ..).hom

lemma back_through (f : Mor (s x a) (s x a')) (b) :
    (s.assoc ..).hom ≫ₐ back f b = s.map f (aid b) ≫ₐ (s.assoc ..).hom :=
  IsoA.hom_inv_seq ..

structure Columns (v : s.Move t F) (p : Mor y (F x))
    (link : ∀ {a a' : A}, Mor (s x a) (s x a') → Mor (t y a) (t y a') → Prop) : Prop where
  turns {a a' : A} {f g} : link f g → Turn (lift v p a) (lift v p a') f g
  close {a a' : A} {f : Mor (s x a) (s x a')} {g} : link f g → ∀ b, link (back f b) (back g b)
  generate (a : A) (P : Mor (t y a) (t y a) → Prop) :
    P 0 → (∀ g h, P g → P h → P (g + h)) →
    (∀ f (g : Mor (t y (tUnit A)) (t y a)), link f g → ∀ h, P (h ≫ₐ g)) →
    P (aid _)

private lemma first (cs : s.Coherent) (ct : t.Coherent) (u : Unital v x) (b) :
    Turn (lift v (lift v p (tUnit A)) b) (lift v p (_ ⊗ₒ b))
      (s.assoc ..).hom (t.assoc ..).hom := by
  have i : Turn p p (aid _) (aid _) := by simp [Turn]
  refine trim (i.rise v (tLUnit b).hom)
    ((s.left x).map_isIso (IsoA.hom_isIso _)) ?_
  rw [cs.triangle, ct.triangle]
  refine Turn.rise v ?_ _
  rw [Turn, lift, Mor.seq_assoc, u, t.unit_nat]

variable {link : ∀ {a a'}, Mor (s x a) (s x a') → Mor (t y a) (t y a') → Prop}

/-- To prove the comparison of associators (Turn) at a, b, it is enough after
precomposing by linked g from unit whiskered with b, as these jointly generate.
Pasting the given Turn square for g with the desired square, we get an outer
rectangle which already commutes: also given by pasting the unit case with
the known square for g whiskered. -/
theorem Columns.cross (c : Columns v p @link)
    (cs : s.Coherent) (ct : t.Coherent) (u : Unital v x) (e : p.IsIso) (a b) :
    Cross v x a b := by
  apply test_cross v _ _ e
  let L := lift v (lift v p a) b ≫ₐ F.map (s.assoc ..).hom
  let R := (t.assoc ..).hom ≫ₐ lift v p (a ⊗ₒ b)
  change L = R
  rw [← Mor.aid_seq L, ← Mor.aid_seq R, ← t.map_aid]
  refine c.generate a (fun g => t.map g (aid b) ≫ₐ L = t.map g (aid b) ≫ₐ R) ?_ ?_ ?_
  · have z : t.map (0 : Mor (t y a) (t y a)) (aid b) = 0 :=
      (t.right b).map_zero _ _
    rw [z, Mor.zero_seq, Mor.zero_seq]
  · intro g h G H
    rw [t.add_map, Mor.add_seq, Mor.add_seq, G, H]
  · intro f g k h
    have early := (c.turns k).rise v (aid b)
    have late := (first cs ct u b).seq (c.turns (c.close k b))
    rw [back_through, back_through] at late
    have eq : t.map g (aid b) ≫ₐ L = t.map g (aid b) ≫ₐ R := by
      unfold L R
      rw [← Mor.seq_assoc, ← early, Mor.seq_assoc, ← F.map_seq, late, Mor.seq_assoc]
    have step := t.map_seq h g (aid b) (aid b)
    rw [Mor.aid_seq] at step
    rw [step, Mor.seq_assoc, eq, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Tale.Cross
