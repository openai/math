module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Ledger

/-!
# Block chart and per-leaf payout
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open ArithmeticGeometry.Langlands.Marker _root_.Finset
open scoped Classical

/-- Exact enumeration of a fiber. -/
structure Tray {I J : Type} (s : I → Prop) (f : J → I) : Prop where
  inj : Function.Injective f
  lands j : s (f j)
  surj i : s i → ∃ j, f j = i

structure Cartogram (I : Type) where
  E : Setoid I
  ht : ℝ
  n : ℝ
  row : ℝ
  d : I → I → ℝ

variable {F : GField} {I Z : Type} [Fintype I]

namespace Leaf

/-- Amplitude and size control over this sector's letters. -/
structure Light (c : I → Leaf F Z) (A B : ℝ) : Prop where
  one : 1 ≤ A
  ratio i j : (c j).amp ≤ A * (c i).amp
  size : (Fintype.card I : ℝ) ≤ B

lemma Light.nn {c : I → Leaf F Z} {A B} (h : Light c A B) :
    0 ≤ A ∧ 0 ≤ B := ⟨zero_le_one.trans h.one,(Nat.cast_nonneg _).trans h.size⟩

lemma Light.restrict {c : I → Leaf F Z} {A B} (h : Light c A B)
    {J : Type} [Fintype J] {f : J → I} (hf : Function.Injective f) : Light (c ∘ f) A B :=
  ⟨h.one, fun _ _ => h.ratio ..,
    (Nat.cast_le.mpr (Fintype.card_le_of_injective f hf)).trans h.size⟩

end Leaf

namespace Cartogram

variable (a : Cartogram I) (v : FinPlace F) (c : I → Leaf F Z) (r : Rates)

/-- Categorical block structure with correct distances. -/
structure Sound : Prop where
  cap : Cap a.d
  nonneg : 0 ≤ a.ht

  face {i j} : a.E.r i j → a.d i j = scale v.p (c i).x * a.ht
  lower i j : i ≠ j → a.d i j ≤ Leaf.d v (c i) (c j)
  across {i j} : ¬a.E.r i j → Leaf.d v (c i) (c j) = a.d i j
  x {i j} : a.E.r i j → (c i).x = (c j).x
  amp {i j} : a.E.r i j → (c i).amp = (c j).amp
  bill {i} {J : Type} [Fintype J] {f : J → I} : Tray (a.E.r i) f →
    (Fintype.card J : ℝ) = a.n ∧
      ∑ j, Leaf.d v (c i) (c (f j)) / scale v.p (c i).x = a.row

def bend (A B : ℝ) : Prop :=
  (r.ρ - 1) * (a.ht * A * B * r.round.Q^2 + max (r.δ - a.row) 0) ≤ r.ε

structure Approved (A B : ℝ) : Prop extends a.Sound v c, Leaf.Light c A B where
  curve : a.bend r A B

abbrev Blk := Quotient a.E
abbrev who (i : I) : a.Blk := Quotient.mk a.E i
abbrev sample (j : a.Blk) : I := j.out

def bunch (i : I) : Bunch := ⟨(c i).x, (c i).amp, a.row⟩

def bonus (load : I → ℝ) (i : I) := ∑ j, a.d i j * ((c j).amp * load j)

/-- Rebate or fee needed to cover external row and terminal cap. -/
def tab := (r.δ - a.row) + a.ht * a.n

variable (fee load hit : I → ℝ)

def book : Book a.Blk where
  d j k := a.d j.out k.out
  width j := a.n * (c j.out).amp
  rod j := (c j.out).rod v.p
  row _ := a.row
  fee j := fee j.out
  load j := load j.out
  hit j := hit j.out

structure Funded (e : ℝ) : Prop where
  fixed ⦃i j⦄ : a.E.r i j → load i = load j
  load_ok i : load i ∈ Set.Icc 0 1
  fee_ok i : 0 ≤ fee i
  hit_ok i : 0 ≤ hit i
  sticker {i j} : a.E.r i j → fee i + r.rate + 3*r.ε ≤ (c j).fee
  paid i : (c i).rod v.p * a.tab r ≤ (c i).rod v.p * fee i + a.bonus c load i * hit i
  warm i : a.bonus c load i * e ≤ (c i).rod v.p * r.ε

variable {a v c r fee load hit}
omit [Fintype I] in
lemma who_eq {i j} : a.who i = a.who j ↔ a.E.r i j := Quotient.eq

omit [Fintype I] in
lemma tray {j : a.Blk} {i : I} (e : a.who i = j) :
    Tray (a.E.r i) (@Subtype.val _ (fun t => a.who t = j)) :=
  ⟨Subtype.val_injective, fun k => who_eq.mp (e.trans k.prop.symm),
   fun l hl => ⟨⟨l,(who_eq.mpr hl).symm.trans e⟩,rfl⟩⟩

omit [Fintype I] in
lemma here {j : a.Blk} {i : I} (e : a.who i = j) : a.E.r i j.out :=
  who_eq.mp (e.trans j.out_eq.symm)

namespace Sound

variable (h : a.Sound v c)
include h

omit [Fintype I] in
lemma rewrite {i j} (e : a.E.r i j) (k) : a.d i k = a.d j k := by
  have et := h.cap.through (le_refl (a.d i j)) k
  rw [min_eq_right, min_eq_right] at et
  · exact et
  · rw [h.cap.symm i j,h.face (a.E.symm e),← h.face (a.E.refl j)]
    exact h.cap.diag ..
  · rw [h.face e,← h.face (a.E.refl i)]
    exact h.cap.diag ..

lemma tied (j : a.Blk) :
    (a.bunch c j.out).Tied v (packets a.who j c) :=
  ⟨⟨⟨j.out,j.out_eq⟩⟩,fun i => h.x (here i.prop),fun i => h.amp (here i.prop),
    fun i => by
      have e := (h.bill (tray i.prop)).2
      rw [h.x (here i.prop)] at e
      exact e⟩

lemma card (j : a.Blk) : (Fintype.card (packet a.who j) : ℝ) = a.n :=
  (h.bill (tray j.out_eq)).1

lemma collect (g : I → ℝ) (hg : ∀ ⦃i j⦄, a.E.r i j → g i = g j) :
    ∑ j : a.Blk, a.n * g j.out = ∑ i, g i := by
  rw [← Fintype.sum_fiberwise a.who g]
  refine sum_congr rfl fun j _ => ?_
  rw [← h.card j,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_congr rfl fun i _ => (hg (here i.prop)).symm

omit [Fintype I] in
lemma rewrite_right {i j} (e : a.E.r i j) (k) : a.d k i = a.d k j := by
  rw [h.cap.symm,h.rewrite e,h.cap.symm]

lemma book_bonus (fee load hit : I → ℝ) (hl : ∀ ⦃i j⦄, a.E.r i j → load i = load j)
    (j) : (a.book v c fee load hit).bonus j = a.bonus c load j.out := by
  unfold Book.bonus bonus
  rw [← h.collect]
  · exact sum_congr rfl fun i _ => by simp only [book]; ring
  · intro _ _ e; rw [h.rewrite_right e,h.amp e,hl e]

lemma book_intercept (fee load hit : I → ℝ) (j) (Q : ℝ) :
    (a.book v c fee load hit).intercept Q 0 j =
      ∑ i, a.d j.out i * ((c i).amp * Q) := by
  unfold Book.intercept
  rw [← h.collect]
  · simp_rw [Book.charge_zero]
    exact sum_congr rfl fun i _ => by simp only [Book.center,book]; ring
  · intro _ _ e; rw [h.rewrite_right e,h.amp e]

omit [Fintype I] in
lemma book_d (fee load hit : I → ℝ) (i j) :
    (a.book v c fee load hit).d (a.who i) (a.who j) = a.d i j := by
  rw [h.rewrite (here (rfl : a.who i = _)),h.rewrite_right (here (rfl : a.who j = _))]
  rfl

end Sound

variable {A B e l Q w : ℝ}

lemma Approved.intercept (h : a.Approved v c r A B)
    (hc : Leaf.Fits v c l Q w) (fee load hit : I → ℝ) (j) :
    (a.book v c fee load hit).intercept Q 0 j ≤
      (c j.out).rod v.p * a.ht * A * B * Q := by
  let i := j.out
  have hA := h.nn.1
  have ha := hc.pos i
  have hq := hc.nn
  have hs := scale_pos v.p (c i).x
  have hn := h.nonneg
  rw [h.book_intercept]
  calc
    _ ≤ ∑ _ : I, (scale v.p (c i).x * a.ht) * (A * (c i).amp * Q) := sum_le_sum fun k _ => by
      have := hc.pos k
      gcongr
      · rw [← h.face (a.E.refl i)]
        exact h.cap.diag ..
      · exact h.ratio i k
    _ ≤ B * ((scale v.p (c i).x * a.ht) * (A * (c i).amp * Q)) := by
      rw [sum_const,card_univ,nsmul_eq_mul]; gcongr; exact h.size
    _ = _ := by dsimp only [i, Leaf.rod]; ring

lemma Funded.warm_book (hf : a.Funded v c r fee load hit e) (h : a.Sound v c) :
    (a.book v c fee load hit).Warm e r.ε :=
  fun j => by rw [h.book_bonus _ _ _ hf.fixed]; exact hf.warm _

lemma Approved.plan (h : a.Approved v c r A B)
    (hf : a.Funded v c r fee load hit e)
    (hc : Leaf.Fits v c l r.round.Q w) (hr : 1 ≤ r.ρ) :
    (a.book v c fee load hit).Plan v c r a.who (fun j => a.bunch c j.out) := by
  have rod i := (mul_pos (hc.pos i) (scale_pos v.p (c i).x)).le
  refine ⟨?_,h.tied,?_,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,fun j => rod _, fun j => (h.tied j).row,
      fun j => hf.fee_ok _,fun j => (hf.load_ok _).1,fun j => (hf.load_ok _).2,
      fun j => hf.hit_ok _,fun j => ?_⟩
    · exact ⟨fun _ _ => h.cap.symm ..,fun _ _ => h.cap.nonneg ..,
        fun _ _ _ => h.cap.ultra ..⟩
    · exact fun j => mul_nonneg (h.card j ▸ Nat.cast_nonneg _) (hc.pos _).le
    rw [h.book_bonus _ _ _ hf.fixed]
    refine le_trans ?_ (hf.paid _)
    simp only [book,Leaf.rod,tab]
    rw [h.face (a.E.refl j.out)]
    exact (by ring : _ = _).le
  · intro j
    simp only [book,bunch,Bunch.width,h.card]
  · intro i j hj
    rw [h.book_d]; exact h.lower i j hj
  · intro i j hj
    rw [h.book_d]; exact h.across (hj ∘ who_eq.mpr)
  · exact fun i => hf.sticker (a.E.symm (here rfl))
  · intro j
    calc
      _ ≤ (r.ρ-1) * (r.round.Q * ((c j.out).rod v.p * a.ht * A * B * r.round.Q)
          + (c j.out).rod v.p * max (r.δ - a.row) 0) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (h.intercept hc ..) hc.nn) le_rfl)
            (sub_nonneg.mpr hr)
      _ ≤ _ := by
        refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h.curve
          (show 0 ≤ (c j.out).rod v.p from rod _))
        simp only [book]
        ring

end Cartogram

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
