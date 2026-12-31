module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Deficit
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous witness for global vertical discrepancy

Given a discrepancy of compact charges (e.g., for `wall:identity`) paid
on a rig as in `tint`, where we have already obtained vertical loss,
improve the global `D` (witness of vertical discrepancy) to be homogeneous
of exactly the measurement order.

Proof: homogeneous projection visible on all the support depth-language,
and Cheap scripts have pure order even on pieces. We can precompose a meter
reading with this projection: it takes any Symbols-consistent reading
to a reading for the projected Symbols.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MvPolynomial

namespace Desk

variable {P : Desk}

private lemma order_one {ι : Type} [Finite ι] (v : ι → ℂ) :
    (Euler.dir v).IsHomogeneous 1 := by
  cases nonempty_fintype ι
  rw [Euler.dir_apply]
  exact .sum _ _ _ fun i _ => (homogeneousSubmodule ..).smul_mem _ (isHomogeneous_X ℂ i)

private lemma project_mem {I : Ideal P.Poly} {n : ℕ} {a : P.Poly}
    (ha : IsHomogeneous a n) (h : a ∈ I) (i) :
    homogeneousComponent i a ∈ I := by
  rw [homogeneousComponent_of_mem ha]
  split
  · exact h
  · exact I.zero_mem

private lemma project_mul {I : Ideal P.Poly} {n : ℕ} {a : P.Poly}
    (ha : IsHomogeneous a n)
    {b} (h : ∀ i, a * homogeneousComponent i b ∈ I) (j) :
    homogeneousComponent j (a * b) ∈ I := by
  rw [← sum_homogeneousComponent b, Finset.mul_sum, map_sum]
  exact I.sum_mem fun i _ =>
    project_mem (ha.mul (homogeneousComponent_isHomogeneous ..)) (h i) _

private lemma project_mul_right {I : Ideal P.Poly} {b : P.Poly}
    (h : ∀ i, homogeneousComponent i b ∈ I) (a : P.Poly) (j) :
    homogeneousComponent j (a * b) ∈ I := by
  rw [← sum_homogeneousComponent a, Finset.sum_mul, map_sum]
  exact I.sum_mem fun _ _ =>
    project_mul (homogeneousComponent_isHomogeneous ..) (fun i => I.mul_mem_left _ (h i)) _

lemma section_vertical {a} (ha : a ∈ P.vertical) :
    ∀ j, homogeneousComponent j a ∈ P.vertical := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨d, rfl⟩ := ha
    exact project_mem (order_one _) (Ideal.subset_span ⟨d, rfl⟩)
  | zero => intro i; rw [map_zero]; exact P.vertical.zero_mem
  | add _ _ _ _ l r =>
    intro i
    rw [map_add]
    exact P.vertical.add_mem (l _) (r _)
  | smul a _ _ l => exact project_mul_right l a

lemma ZeroOn.shade {r a} (h : P.ZeroOn r a) (j) :
    P.ZeroOn r (homogeneousComponent j a) := by
  induction h generalizing j with
  | zero => rw [map_zero]; exact .zero _
  | add _ _ l r => rw [map_add]; exact .add (l _) (r _)
  | mul _ c l => exact project_mul_right (I := P.nullIdeal _) l c _
  | line h => exact project_mem (I := P.nullIdeal _) (order_one _) (ZeroOn.line h) _
  | empty => exact .empty _
  | apart h => exact .apart h _
  | mono i _ l => exact .mono i (l _)
  | cover i _ _ l r => exact .cover i (l _) (r _)
  | factor _ l =>
    exact project_mul (I := P.nullIdeal _) (order_one _) (fun i => ZeroOn.factor (l i)) _

/-- Project a script to one homogeneous order, at every piece. -/
def shade (j : ℕ) (s : P.Script) : P.Script :=
  s.map fun x => (x.1, homogeneousComponent j x.2)

variable {j : ℕ} {s t u : P.Script}

lemma shade_whole (a : P.Poly) (j) :
    shade j (P.whole a) = P.whole (homogeneousComponent j a) := rfl

lemma in_shade {d a} (h : (d, a) ∈ shade j s) :
    ∃ b, (d, b) ∈ s ∧ homogeneousComponent j b = a := by
  obtain ⟨⟨_, b⟩, hh, eq⟩ := List.mem_map.mp h
  cases eq
  exact ⟨_, hh, rfl⟩

lemma Sound.shade (h : P.Sound s) (j) : P.Sound (shade j s) where
  cover := by
    unfold Desk.shade
    rw [List.map_map]
    exact h.cover
  overlap p q := by
    obtain ⟨_, a, rfl⟩ := in_shade p
    obtain ⟨_, b, rfl⟩ := in_shade q
    simpa only [map_sub] using (h.overlap a b).shade j

lemma Blend.shade {z} (h : P.Blend s t z u) (j) :
    P.Blend (shade j s) (shade j t) z (shade j u) := by
  intro _ _ _ _ _ _ p q r
  obtain ⟨_, a, rfl⟩ := in_shade p
  obtain ⟨_, b, rfl⟩ := in_shade q
  obtain ⟨_, c, rfl⟩ := in_shade r
  simpa only [map_sub, map_add, map_smul] using (h a b c).shade j

lemma Formula.shade {r a} (h : P.Formula s r a) (j) :
    P.Formula (shade j s) r (homogeneousComponent j a) := by
  intro _ _ p
  obtain ⟨_, b, rfl⟩ := in_shade p
  simpa only [map_sub] using (h b).shade j

open Collapse

private lemma order_cost {ι : Type} [Finite ι] {a : MvPolynomial ι ℂ} {u c}
    (h : Cost u j a c) : IsHomogeneous a j ∧ 0 ≤ c := by
  induction h with
  | zero => exact ⟨isHomogeneous_zero _ _ _, le_rfl⟩
  | one => exact ⟨isHomogeneous_one _ _, zero_le_one⟩
  | step _ _ l =>
    refine ⟨?_, l.2⟩
    rw [add_comm _ 1]
    exact (order_one _).mul l.1
  | add _ _ l r => exact ⟨l.1.add r.1, add_nonneg l.2 r.2⟩
  | smul _ _ l => exact
      ⟨(homogeneousSubmodule ..).smul_mem _ l.1, mul_nonneg (norm_nonneg _) l.2⟩
  | mono _ h l => exact ⟨l.1, l.2.trans h⟩

private lemma project_cost {ι : Type} [Finite ι] {a : MvPolynomial ι ℂ} {u c}
    (h : Cost u j a c) (n) : Cost u j (homogeneousComponent n a) c := by
  obtain ⟨ord, nn⟩ := order_cost h
  rw [homogeneousComponent_of_mem ord]
  split
  · exact h
  · exact .mono .zero nn

variable {c : ℝ} {pay : Set P.E} {r : List P.E} {free : Set (P.ι → ℝ)} {dep : ℕ}

lemma Budget.shade (h : P.Budget s j c pay r free dep) (n) :
    P.Budget (shade n s) j c pay r free dep := by
  induction h with
  | leaf h e => exact .leaf (project_cost h _) (e.shade _)
  | cover i _ _ l r => exact .cover i l r
  | spend he _ _ l r => exact .spend he l r

lemma Budget.monochrome (h : P.Budget s j c pay r free dep)
    {d b} (hb : (d, b) ∈ s) :
    P.ZeroOn (d :: r) (b - homogeneousComponent j b) := by
  induction h with
  | leaf h e =>
    refine (e hb).trans ?_
    have g := (e hb).shade j
    rw [map_sub, homogeneousComponent_eq_self (order_cost h).1] at g
    exact g.symm
  | cover i _ _ l r =>
    obtain ⟨x, hx, h⟩ := i
    exact .cover ⟨x, List.mem_cons_of_mem _ hx, h⟩
      (l.larger (List.Perm.swap ..).subset)
      (r.larger (List.Perm.swap ..).subset)
  | spend _ _ _ _ r => exact r

lemma Budget.agree (h : P.Budget s j c pay [P.top] free dep) (g : P.Sound s) :
    P.Agree s (Desk.shade j s) := by
  intro d e _ _ p q
  obtain ⟨_, b, rfl⟩ := in_shade q
  refine (g.overlap p b).trans ((h.monochrome b).mono ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl|rfl)
  · exact ⟨_, .inr rfl, .refl _⟩
  · exact ⟨_, .inl rfl, P.dom_top _⟩

end Desk

namespace Direction

variable {σ : Type} {L : Lab σ} {d : Direction L} {s : d.desk.Script}

lemma Cheap.shade {t r y} (h : d.Cheap s t r y) (j) :
    d.Cheap (Desk.shade j s) t r y where
  sound := h.sound.shade _
  pos := h.pos
  nn := h.nn
  budget := by
    obtain ⟨_, _, h, i⟩ := h.budget
    exact ⟨_, _, h.shade _, i⟩

lemma Cheap.agree {t r y} (h : d.Cheap s t r y) :
    d.desk.Agree s (Desk.shade t.j s) := by
  obtain ⟨_, _, b, _⟩ := h.budget
  exact b.agree h.sound

lemma Eligible.shade (h : d.Eligible s) (j) : d.Eligible (Desk.shade j s) := by
  obtain ⟨_, _, _, i, h⟩ := h
  exact ⟨_, _, _, i, h.shade _⟩

end Direction

namespace Wall.Ordnance

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  {q : Counter S σ}

def Meter.shade (u : Meter q) (j : ℕ) : Meter q where
  eval s := u.eval (Desk.shade j s)
  blend hs ht hw h := u.blend (hs.shade _) (ht.shade _) (hw.shade _) (h.shade _)

lemma Meter.Symbols.shade {u : Meter q} {L} (h : u.Symbols L) (j) :
    (u.shade j).Symbols (L.comp (homogeneousComponent j)) :=
  fun _ _ _ i k g => h (i.shade _) (k.shade _) (g.shade _)

/-- Linear span of readings of eligible scripts, budgeted at order `j`. -/
def tint (q : Counter S σ) (j : ℕ) : Submodule ℂ (Meter q → ℂ) :=
  Submodule.span ℂ {f | ∃ s, f = (fun u => u.eval s) ∧ q.dir.Eligible s ∧
    ∃ t r y, t.j = j ∧ q.dir.Cheap s t r y}

lemma tinted {j F} (h : F ∈ tint q j) (u : Meter q) : F u = F (u.shade j) := by
  induction h using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨_, rfl, i, t, _, _, hj, k⟩ := hs
    subst j
    exact u.agree i (i.shade _) k.agree
  | zero => rfl
  | add _ _ _ _ l r => exact congrArg₂ (·+·) l r
  | smul z _ _ h => exact congrArg (z • ·) h

/-- Sharpened global vertical discrepancy for prices of order-`j` measurements. -/
theorem Interval.loss_grade {m : Interval} {F : Meter q → ℂ} {j}
    (h : F ∈ m.loss q) (g : F ∈ tint q j) :
    ∃ a ∈ q.desk.vertical, IsHomogeneous a j ∧
      ∀ (u : Meter q) (L), u.Symbols L → F u = L a := by
  obtain ⟨b, k, t⟩ := loss_vertical h
  exact ⟨_, Desk.section_vertical k j, homogeneousComponent_isHomogeneous ..,
    fun u L e => (tinted g u).trans (t _ _ (e.shade j))⟩

end Wall.Ordnance

end OAI.NumberTheory.Langlands.LatticeModifications
