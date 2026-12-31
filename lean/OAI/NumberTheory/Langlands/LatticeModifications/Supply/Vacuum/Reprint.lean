module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Fixture

/-!
# Extending plain tests to signed tests

Single: split to principal words X,Y. Compare the two blank
increments, using rank closeness to move insertion across the shifts.
Bank: split the first word and move the resulting row across one blank
increment, using the weighted rank gain bound.

This last step to Checks is independent of the realization on badges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N]

def Printed (c : Cost N) (v : Book N Token) (s : Scale)
    (b : Bank) (A C : Tokens) (m : Marker) (t : Option ℝ) (e : ℝ) :=
  Row c (fun i => v.mul (A ∪ b.word i) (C \ b.word i) (A ∪ C))
    (b.copies s m) t (e * s.unit m)

structure Reprint (T : Tray) (F : Face) (c : Cost N) (v : Book N Token) (s : Scale)
    (vol : (Col → ℝ) → ℝ) (j : Job) : Prop where
  hw : c.Workshop
  valid : v.Valid T.kit.tokens
  rank {A m} : TestWord F T.kit j.R' A m →
    |c.rank (v.v A) / s.unit m - vol A.widthR| ≤ j.e
  push {A B C m} : TestWord F T.kit j.R' A m → TestWord F T.kit j.R' C m →
    CatWords A B C → Blank B → High c (v.mul A B C) (j.e * s.unit m)
  plain {A B m} : TestWord F T.kit j.R A m → Box F T.kit j.R B →
    Disjoint A B → T.kit.Before B m.word → A.Plain → B.Plain →
    Single c (v.mul A B (A ∪ B)) none (j.e * s.unit m)
  trim_plain {A B m n} : TestWord F T.kit j.R A m → TestWord F T.kit j.R B n →
    Disjoint A B → T.kit.Before B m.word → A.Plain → B.Plain → Margin F j.d B →
    Single c (v.mul A B (A ∪ B)) (some (j.η * s.unit n)) (j.e * s.unit m)
  print_plain {A C b m} : Fixture T F j b A C m → A.Plain →
    ∀ t, (t = none ∨ (t = some (j.η * s.unit m) ∧ Margin F j.d C)) →
    Printed c v s b A C m t (2*j.e)
  ratio {A m} : TestWord F T.kit j.R A m →
    ∀ b : Bank, b.Fits T.kit A m → b.ratio s m ≤ 5*j.e

variable {T : Tray} {F : Face} {c : Cost N} {v : Book N Token} {s : Scale}
  {vol : (Col → ℝ) → ℝ} {j : Job}
  {A X B Y C : Tokens} {m n : Marker} {b : Bank}

lemma Printed.mono {t e f} (p : Printed c v s b A C m t e) (k : e ≤ f) :
    Printed c v s b A C m t f := by
  intro _ _ a d g v i
  exact (p a d g v i).trans (mul_le_mul_of_nonneg_right k (s.unit_pos _).le)

lemma lift_cat_left (s : X ⊆ A) (d : Disjoint A B) :
    CatWords (X ∪ B) (A \ X) (A ∪ B) :=
  ⟨disjoint_union_left.mpr ⟨sdiff_disjoint.symm,d.symm.mono_right sdiff_subset⟩,
    by rw [union_assoc,union_comm B,←union_assoc,union_sdiff_of_subset s]⟩

lemma lift_cat_right (s : Y ⊆ B) (d : Disjoint A B) :
    CatWords (A ∪ Y) (B \ Y) (A ∪ B) :=
  ⟨disjoint_union_left.mpr ⟨d.mono_right sdiff_subset,sdiff_disjoint.symm⟩,
    by rw [union_assoc,union_sdiff_of_subset s]⟩

lemma lift_cat (s : X ⊆ A) : CatWords X (A \ X) A :=
  ⟨sdiff_disjoint.symm,union_sdiff_of_subset s⟩

namespace Reprint

open Fixture

variable (h : Reprint T F c v s vol j)
include h

lemma rank_gain (a : TestWord F T.kit j.R' A m)
    (u : TestWord F T.kit j.R' C m) (e : C.width = A.width) :
    c.rank (v.v C) - c.rank (v.v A) ≤ 2 * (j.e*s.unit m) := by
  have x := (abs_le.mp (h.rank a)).1
  have y := (abs_le.mp (h.rank u)).2
  rw [show C.widthR = A.widthR by unfold Tokens.widthR; rw [e]] at y
  rw [←mul_assoc,← div_le_iff₀ (s.unit_pos m),sub_div]
  linarith

variable [RotorKit.{0,0}]

lemma from_split (a : TestWord F T.kit j.R A m) (b : Box F T.kit j.R B)
    (d : Disjoint A B) (e : T.kit.Before B m.word)
    (x : Principal A X) (y : Principal B Y)
    {t : Option ℝ}
    (k : Single c (v.mul X Y (X ∪ Y)) t (j.e * s.unit m)) :
    Single c (v.mul A B (A ∪ B)) t (5*j.e*s.unit m) := by
  have a' := a.principal x
  have b' := b.principal y
  have e' := e.mono y.subset Subset.rfl

  have d' := d.mono_right y.subset
  have d'' := d'.mono_left x.subset
  have u := a'.union b' d'' e'
  have w := a.union b' d' e'
  have z := a.union b d e
  have L := lift_cat_left x.subset d'
  have R := lift_cat_right y.subset d
  obtain ⟨l,rl,ll⟩ := h.push u w L (blank_principal x)
  obtain ⟨o,ro,lo⟩ := h.push w z R (blank_principal y)
  have g := h.rank_gain (a'.mono j.small) (a.mono j.small) x.width.symm
  have valid := h.valid

  intro _ _; refine Right.single h.hw (Right.book valid ⟨d',rfl⟩ R (lift_cat y.subset) z.valid o) ro
    (Left.single h.hw.toMeter (Left.book valid ⟨d'',rfl⟩ L (lift_cat x.subset) w.valid l) rl k le_rfl)
    ?_
  linarith only [ll,lo,g]

lemma single (a : TestWord F T.kit j.R A m) (b : Box F T.kit j.R B)
    (d : Disjoint A B) (e : T.kit.Before B m.word) :
    Single c (v.mul A B (A ∪ B)) none (5*j.e*s.unit m) := by
  obtain ⟨X,x⟩ := a.toBox.split; obtain ⟨Y,y⟩ := b.split
  have k := d.mono x.subset y.subset
  intro _ _; exact h.from_split a b d e x y
    (h.plain (a.principal x) (b.principal y) k (e.mono y.subset Subset.rfl) x.plain y.plain)

lemma trim (a : TestWord F T.kit j.R A m) (b : TestWord F T.kit j.R B n)
    (d : Disjoint A B) (e : T.kit.Before B m.word) (g : Margin F j.d B) :
    Single c (v.mul A B (A ∪ B))
      (some (j.η * s.unit n)) (5*j.e*s.unit m) := by
  obtain ⟨X,x⟩ := a.toBox.split; obtain ⟨Y,y⟩ := b.toBox.split

  have m' : Margin F j.d Y := by
    unfold Margin Tokens.widthR
    rw [y.width]; exact g
  intro _ _
  exact h.from_split a b.toBox d e x y
    (h.trim_plain (a.principal x) (b.principal y)
      (d.mono x.subset y.subset) (e.mono y.subset Subset.rfl) x.plain y.plain m')

omit [RotorKit] in
lemma print_final (g : Fixture T F j b A C m) (t : Option ℝ)
    (o : t = none ∨ (t = some (j.η * s.unit m) ∧ Margin F j.d C)) :
    Printed c v s b A C m t (5*j.e) := by
  obtain ⟨X,x⟩ := g.first.split
  have f := g.principal x
  have k := lift_cat_left x.subset g.disj
  obtain ⟨z,rv,l⟩ := h.push f.total g.total k (blank_principal x)
  have valid := h.valid
  have y i := lift_cat_left x.subset (g.disj.mono_right (g.word_sub i))
  intro _ _
  refine left_row h.hw.toMeter
    (fun i => Left.book valid (f.cat i) k (y i) g.total.valid z) rv
    (h.print_plain f x.plain t o) ?_
  have bound i := h.rank_gain ((f.left i).mono j.small) ((g.left i).mono j.small) (by
    rw [Tokens.width_union (g.disj.mono_right (g.word_sub i)),
        Tokens.width_union (f.disj.mono_right (f.word_sub i)), x.width])
  refine le_trans (add_le_add le_rfl
      (Bank.sum_le (show 0 ≤ 2*j.e from by linarith [j.epos]) fun i => ?_)) ?_
  · rw [mul_assoc]; exact bound _
  · linarith only [l]

lemma checks :
    Checks T.kit F s v c vol j.R (5*j.e) j.d j.η j.count where
  rank a := (h.rank (a.mono j.small)).trans (by linarith [j.epos])
  insert a b d e := by intro _ _; exact h.single a b d e
  trim a b d e l := by intro _ _; exact h.trim a b d e l
  bank a c p d _ b f e n t o := by
    intro _ _
    exact h.print_final ⟨a,c,p,d,f,e,n⟩ t o
  ratio a _ b f := h.ratio a b f

end Reprint
end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
