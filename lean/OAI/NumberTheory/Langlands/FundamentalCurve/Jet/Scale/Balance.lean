module

public import OAI.NumberTheory.Langlands.RankedGrade
import Mathlib.Tactic.Linarith

/-!
# Balance and tight steps

A cut X in a tensor product, after subtracting an expected share of length, gives a
supermodular potential on cuts in the spectator. Estimates compose through tight steps.
This elementary calculus applies generically or in an evaluation (non-strict length).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

variable {S M : Type*} [Lattice S] [Lattice M]

/-- Cylinder with two length valuations and a coefficient h (proposed rank factor). -/
structure Scale (S M : Type*) [Lattice S] [Lattice M] where
  s : Subrank S
  r : Subrank M
  R : S → M
  sup (a b) : R (a ⊔ b) = R a ⊔ R b
  inf (a b) : R (a ⊓ b) = R a ⊓ R b
  h : ℝ

namespace Scale

variable (C : Scale S M) {x : M} {a b c : S}

theorem mono : Monotone C.R := fun a b hab => by
  rw [← sup_eq_right, ← C.sup, sup_eq_right.mpr hab]

def gr (a b : S) (x : M) := grCut (C.R a) (C.R b) x
def pot (x : M) (a : S) := C.r (x ⊓ C.R a) - C.h * C.s a

theorem gr_eq (hab : a ≤ b) (x : M) :
    C.r (C.gr a b x) - C.r (C.R a) - C.h * (C.s b - C.s a) = C.pot x b - C.pot x a := by
  rw [gr, C.r.grCut_sub (C.mono hab)]
  unfold pot
  ring

theorem super_eq (x : M) (a b : S) :
    C.pot x (a ⊔ b) + C.pot x (a ⊓ b) - (C.pot x a + C.pot x b) =
      C.r.dist (x ⊓ C.R a ⊔ x ⊓ C.R b) (x ⊓ C.R (a ⊔ b)) := by
  have h := C.r.mod (x ⊓ C.R a) (x ⊓ C.R b)
  rw [inf_inf_inf_comm, inf_idem, ← C.inf] at h
  rw [C.r.dist_of_le (sup_le (inf_le_inf le_rfl (C.mono le_sup_left))
    (inf_le_inf le_rfl (C.mono le_sup_right)))]
  unfold pot
  linarith [congrArg (C.h * ·) (C.s.mod a b)]

theorem supermod (x : M) (a b : S) :
    C.pot x a + C.pot x b ≤ C.pot x (a ⊔ b) + C.pot x (a ⊓ b) :=
  sub_nonneg.mp ((C.r.dist_nonneg _ _).trans_eq (C.super_eq x a b).symm)

/-- Balance on an interval up to an error. -/
def Bound (x : M) (a b : S) (e : ℝ) : Prop :=
  ∀ c, a ≤ c → c ≤ b → C.pot x c - C.pot x a ≤ e

theorem Bound.add {C : Scale S M} {e f : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : C.Bound x a b e) (k : C.Bound x b c f) : C.Bound x a c (e + f) := by
  intro d had hdc
  linarith [h (b ⊓ d) (le_inf hab had) inf_le_left, k (b ⊔ d) le_sup_left (sup_le hbc hdc),
    C.supermod x b d]

/-- Cylinders on the left of the tensor product have constant potential. -/
def Flat (x : M) : Prop := ∀ a b, C.pot x a = C.pot x b

theorem bound_gap [IsModularLattice M] {y : M} {e : ℝ} (hy : C.Flat y)
    (h : C.r.gap (C.gr a b x) (C.gr a b y) ≤ e) : C.Bound x a b e := by
  intro c hac hcb
  have g := C.r.gap_grCut_add (C.mono hac) (C.mono hcb) x y
  have hh : C.r (C.gr a c x) - C.r (C.gr a c y) ≤ e :=
    (C.r.sub_le_gap _ _).trans
      ((le_add_of_nonneg_right (C.r.gap_nonneg _ _)).trans (g.trans h))
  linarith [C.gr_eq hac x, C.gr_eq hac y, hy c a]

theorem bound_gr [IsModularLattice M] {e : ℝ} (h : C.Bound x a b e) (hac : a ≤ c) (hcb : c ≤ b) :
    C.r (C.gr a b x ⊓ C.R c) - C.r (C.R a) ≤ C.h * (C.s c - C.s a) + e := by
  rw [gr, grCut_inf (C.mono hac) (C.mono hcb)]
  change C.r (C.gr a c x) - _ ≤ _
  linarith [C.gr_eq hac x, h c hac hcb]

/-- Tight steps. -/
def Tight (x : M) (a : S) : Prop := ∀ b, C.pot x b ≤ C.pot x a

variable {C}

theorem Flat.tight (h : C.Flat x) (a : S) : C.Tight x a := fun b => (h b a).le

namespace Tight

theorem sup (ha : C.Tight x a) (hb : C.Tight x b) : C.Tight x (a ⊔ b) :=
  fun c => by linarith [ha c, hb (a ⊓ b), C.supermod x a b]

theorem inf (ha : C.Tight x a) (hb : C.Tight x b) : C.Tight x (a ⊓ b) :=
  fun c => by linarith [ha c, hb (a ⊔ b), C.supermod x a b]

theorem eq (ha : C.Tight x a) (hb : C.Tight x b) : C.pot x a = C.pot x b :=
  (hb a).antisymm (ha b)

theorem gr_rank (ha : C.Tight x a) (hb : C.Tight x b) (hab : a ≤ b) :
    C.r (C.gr a b x) = C.r (C.R a) + C.h * (C.s b - C.s a) := by
  linarith [C.gr_eq hab x, ha.eq hb]

theorem gr_sup (hb : C.Tight x b) (hc : C.Tight x c) (a : S) :
    C.r.dist (C.gr a b x ⊔ C.R c) (C.gr (a ⊔ c) (b ⊔ c) x) = 0 := by
  apply le_antisymm _ (C.r.dist_nonneg ..)
  have h : C.gr a b x ⊔ C.R c = x ⊓ C.R b ⊔ x ⊓ C.R c ⊔ C.R (a ⊔ c) := by
    rw [gr, grCut, sup_assoc, ← C.sup, sup_assoc,
      sup_eq_right.mpr (inf_le_right.trans (C.mono le_sup_right))]
  rw [h, gr, grCut]
  refine (le_add_of_nonneg_right (C.r.dist_nonneg ..)).trans
    ((C.r.dist_sup_inf ..).trans ?_)
  rw [C.r.dist_self, ← C.super_eq]
  linarith [hb (b ⊔ c), hc (b ⊓ c)]

theorem gr_inf (ha : C.Tight x a) (hb : C.Tight x b) (hc : C.Tight x c) (hab : a ≤ b) :
    C.r.dist (C.gr a b x ⊓ C.R c) (C.gr (a ⊓ c) (b ⊓ c) x) = 0 := by
  have h : C.gr (a ⊓ c) (b ⊓ c) x ≤ C.gr a b x ⊓ C.R c :=
    le_inf (grCut_mono (C.mono inf_le_left) (C.mono inf_le_left) le_rfl)
      (sup_le (inf_le_right.trans (C.mono inf_le_right)) (C.mono inf_le_right))
  have hmod := C.r.mod (C.gr a b x) (C.R c)
  rw [C.r.eq_of_zero (hb.gr_sup hc a),
    (ha.sup hc).gr_rank (hb.sup hc) (sup_le_sup hab le_rfl), ha.gr_rank hb hab, C.sup] at hmod
  rw [C.r.dist_comm, C.r.dist_of_le h,
    (ha.inf hc).gr_rank (hb.inf hc) (inf_le_inf hab le_rfl), C.inf]
  linarith [congrArg (C.h * ·) (C.s.mod a c), congrArg (C.h * ·) (C.s.mod b c),
    C.r.mod (C.R a) (C.R c)]

end Tight

variable (C)

/-- Comparison error between grades. -/
def err (x y : M) (a b : S) : ℝ := C.r.dist (C.gr a b x) (C.gr a b y)

theorem err_nonneg (x y : M) (a b : S) : 0 ≤ C.err x y a b := C.r.dist_nonneg ..

theorem err_triangle (x y z : M) (a b : S) :
    C.err y z a b ≤ C.err x y a b + C.err x z a b := by
  unfold err
  rw [C.r.dist_comm (C.gr a b x)]
  exact C.r.dist_triangle ..

section
variable [IsModularLattice M]

theorem err_add (x y : M) (hab : a ≤ b) (hbc : b ≤ c) :
    C.err x y a b + C.err x y b c ≤ C.err x y a c :=
  C.r.dist_grCut_add (C.mono hab) (C.mono hbc) x y

theorem err_mono {d : S} (x y : M) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    C.err x y b c ≤ C.err x y a d := by
  linarith [C.err_add x y hab hbc, C.err_add x y (hab.trans hbc) hcd,
    C.err_nonneg x y a b, C.err_nonneg x y c d]

end

theorem err_grCut {y : M} {d : S} (hy : C.Flat y)
    (ha : C.Tight x a) (hb : C.Tight x b) (hc : C.Tight x c) (hd : C.Tight x d) (hcd : c ≤ d) :
    C.err x y (grCut a b c) (grCut a b d) ≤ C.err x y c d := by
  calc
    _ ≤ C.err x y (c ⊓ b) (d ⊓ b) :=
      (C.r.dist_congr ((hd.inf hb).gr_sup ha _) ((hy.tight _).gr_sup (hy.tight _) _)).symm.trans_le
        (C.r.dist_sup_right ..)
    _ ≤ _ :=
      (C.r.dist_congr (hc.gr_inf hd hb hcd)
        ((hy.tight _).gr_inf (hy.tight _) (hy.tight _) hcd)).symm.trans_le (C.r.dist_inf_right ..)

end Scale
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
