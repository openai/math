module

public import OAI.NumberTheory.RankCircuits.Bose.Bundle
public import Mathlib.Algebra.Polynomial.Taylor

/-! # A fresh row -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip

open Polynomial

namespace Device
variable [CommRing A] [Algebra K A]

@[simps!]
abbrev outputLeg (r : Pair S) : Device S ℕ :=
  atom r.site (fun e : ℕ => -(r.score*e)) id

/-- Close the row, turning a polynomial device into a device over A by taking
coefficients; append the row leg. -/
@[simps!]
abbrev row (r : Pair S) (D : Device S A[X]) : Device S A :=
  D.join (outputLeg r) fun p n => Polynomial.coeff p n

@[simps!]
abbrev inject (D : Device S A) : Device S A[X] :=
  D.map C

@[simps!]
abbrev rowRead (R : Reader S K A) (r : Pair S) : Reader S K A[X] :=
  R.join (outputLeg r) fun l e => l.comp ((lcoeff A e).restrictScalars K)

lemma bill_row (R : Reader S K A) (r) (D : Device S A[X]) :
    bill P R (D.row r) = bill P (rowRead R r) D := by
  let e : R.X × (D.X × ℕ) ≃ (R.X × ℕ) × D.X :=
    (Equiv.prodCongr (.refl _) (.prodComm ..)).trans (Equiv.prodAssoc ..).symm
  unfold bill
  refine price_eq P e (fun _ _ _ h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩) (fun _ => rfl) ?_
  rintro ⟨i,x,n⟩
  exact (add_assoc ..).symm.trans (add_right_comm ..)

variable {P}

lemma Le.row {D E : Device S A[X]} (h : Le P D E) (r) :
    Le P (D.row r) (E.row r) := by
  refine ⟨fun R => ?_⟩
  rw [bill_row,bill_row]
  exact h.test _

lemma Same.row {D E : Device S A[X]} (h : Same P D E) (r) :
    Same P (D.row r) (E.row r) :=
  (h.le.row r).antisymm (h.ge.row r)

lemma row_inject (D : Device S A[X]) (B : Device S A) (r) :
    Same P ((B.inject.prod D).row r) (B.prod (D.row r)) :=
  same_equiv (.prodAssoc ..) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
    (fun _ => Polynomial.coeff_C_mul ..) (fun _ => add_assoc ..)

lemma row_bonus (D : Device S A[X]) (b : ℝ) (r) :
    Same P ((D.bonus b).row r) ((D.row r).bonus b) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => add_right_comm ..)

lemma row_tap (r : Pair S) (D : Device S A[X]) :
    Same P ((D.prod (tap r.site r.score Polynomial.X)).row r) (D.row r) := by
  refine Le.antisymm ?_ (((stock_tap ..).fst D).row _)
  refine le_mul
    (fun p => (p.1.1,p.2-p.1.2))
    (fun p => if p.1.2 ≤ p.2 then 1 else 0)
    (fun i _ _ h => ⟨h.1.1,fun e => congrArg₂ _ (h.2 e) (h.1.2 e)⟩)
    (Layout.At.pure (s:=r.site) ?_) ?_ ?_
  · intro p q h
    simp [h.1.2 rfl,h.2 rfl]
  · rintro ⟨⟨x,n⟩,e⟩
    simp [Polynomial.coeff_mul_X_pow']
  · rintro ⟨⟨x,n⟩,e⟩
    by_cases h : n ≤ e
    · simp [h,Nat.cast_sub h]
      linarith
    · simp [h]

/-- Slide the row variable by a signal tapped at the row pair. -/
lemma row_slide (r : Pair S) (z : A) (D : Device S A[X]) :
    Le P ((D.map (taylorAlgHom z)).row r)
      ((D.row r).prod (tap r.site r.score z)) := by
  let F (x : D.X) (e : ℕ) := Finset.range ((hasseDeriv e (D.val x)).natDegree+1)
  refine le_sum ((Set.finite_singleton _).subset (Layout.supp_atom r.site ℕ))
    (fun p => ((p.1.1,p.2+p.1.2),p.2)) (fun p => (p.2+p.1.2).choose p.1.2)
    (fun i _ _ h => ⟨⟨h.1.1,fun e => congrArg₂ _ (h.2 e) (h.1.2 e)⟩,h.2⟩)
    (Layout.At.pure (s:=r.site) ?_) (fun x => F x.1 x.2)
    ?_ ?_ ?_
  · intro p q h; simp [h.1.2 rfl,h.2 rfl]
  · rintro ⟨x,e⟩ j hj
    simp [F] at hj
    rw [← smul_eq_zero]
    simp [Algebra.smul_def, ← mul_assoc, ← hasseDeriv_coeff,coeff_eq_zero_of_natDegree_lt hj]
  · rintro ⟨x,e⟩
    simp [taylor_coeff, eval_eq_sum_range, F, Algebra.smul_def, hasseDeriv_coeff, mul_assoc]
  · rintro ⟨⟨x,e⟩,j⟩ _ _
    have : Real.log (v ((j+e).choose e)) ≤ 0 :=
      Real.log_nonpos (v.nonneg _) (P.ultra.apply_natCast_le_one (by simp) (map_one _))
    simp
    linarith

/-- Restrict to weight zero when there are no negative weights. -/
lemma le_deg (D E : Device S A) (e : D.X ≃ E.X)
    (hl : D.loc.Local E.loc e) (hw : ∀ x, D.w x = E.w (e x))
    (d : D.X → ℝ) (hd : D.loc.IsScore d)
    (target : ∀ x, d x ≠ 0 → D.val x = 0)
    (source : ∀ x, d x < 0 → E.val (e x) = 0)
    (same : ∀ x, d x = 0 → D.val x = E.val (e x)) :
    Le P D E := by
  let E' : Device S A := { D with val := fun x => E.val (e x) }
  refine Le.trans (E:=E') ?_ (same_equiv (D:=E') e hl (fun _ => rfl) hw).le
  refine ⟨fun R => ?_⟩
  unfold bill price
  apply P.sector_le_deg_zero (hd.pull (R.loc.local_snd D.loc))
  · intro p h
    exact (congrArg (R.val p.1) (source p.2 h)).trans (map_zero _)
  · intro p h
    exact congrArg (R.val p.1) (same p.2 h)
  · intro p h
    by_contra hn
    exact h ((congrArg (R.val p.1) (target p.2 hn)).trans (map_zero _))

end Device
