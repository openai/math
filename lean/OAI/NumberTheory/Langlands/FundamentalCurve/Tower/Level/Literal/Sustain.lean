module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Roll
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Tuned
public import OAI.NumberTheory.Langlands.ED.Framed.Pull

/-!
# Coordinates from their own positions, and Vandermonde pivots

To read off single-position embedding coordinates for att:marks.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Arith Spool
open scoped Ac Matrix

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e r : Type} [Fintype d] [Fintype e] [Fintype r]
variable {n : ℕ}
variable {a : Instrument n d X} {A : Annex L} {α : Accent A n d} {z : a.C}

/-- The fresh parameter works for any universally generating tuple,
even in frames for row substitutions. -/
lemma Tuned.pivot [Division.Laws] (h : Tuned A a α z) (M : Matrix r d GaussRat)
    {W V : Width r} {m : ℕ} (s : Fin m → Division.Arrow W V)
    (hg : ∀ (C : CommAlgCat.{0} B.k) (t : Framed B.k r C),
      Ideal.span (Set.range (fun j => t.eval (s j))) = ⊤) :
    IsUnit (∑ j, z ^ j.val * (a.frame.pull M).eval (s j)) := by
  induction h with
  | fresh _ _ pad _ _ _ hz =>
    rw [pad.frame, ← Framed.map_pull]
    exact hz _ _ (hg _ _)
  | @pads _ _ b _ _ f z _ _ pad ih =>
    rw [pad.frame, ← Framed.map_pull]
    simpa only [Framed.eval_map, map_sum, map_mul, map_pow] using ih.map f

lemma Tuned.act (h : Tuned A a α z) (p q) : a.act p z = a.act q z := by
  induction h with
  | fresh _ _ _ _ _ h _ => exact KEnd.hom.injective ((h p).trans (h q).symm)
  | pads _ _ pad ih => rw [pad.act, pad.act, ih]


namespace Instrument
variable [Division.Laws]

/-- Inductive invariant at the leaf of a certificate. -/
def Holds (a : Instrument n d X) (i : Fin n) (M : Matrix r d GaussRat) : Prop :=
  ∃ (C : CommAlgCat.{0} B.k) (t : Framed B.k r C) (f : C →ₐ[B.k] a.C),
    a.frame.pull M = t.map f ∧
    ∀ {p q}, p i = q i → ∀ x, a.act p (f x) = a.act q (f x)

variable {i : Fin n}

lemma Solo.holds {Q : B.R.NG} {a : Instrument n d (hard L Q)} {D}
    (h : a.Solo i D) (M : Matrix r d GaussRat) : a.Holds i M :=
  ⟨a.C, a.frame.pull M, AlgHom.id .., rfl, fun he _ => by rw [h.act he]⟩

lemma Pads.holds {c : Instrument n d (X.tensor Z)} {f}
    (h : a.Pads c f) {M : Matrix r d GaussRat} (ha : a.Holds i M) : c.Holds i M := by
  obtain ⟨C,t,g,h₁,h₂⟩ := ha
  refine ⟨C,t,f.comp g, ?_, fun he x => ?_⟩
  · rw [h.frame, ← Framed.map_pull, h₁, Framed.map_comp]
  · rw [AlgHom.comp_apply, h.act, h.act, h₂ he]

variable {b : Instrument n e Y} {c : Instrument n (d ⊕ e) (X.tensor Y)}
variable {f : a.C →ₐ[B.k] c.C} {g : b.C →ₐ[B.k] c.C}

lemma Mix.holds₁ [DecidableEq d] (h : a.Mix b c f g) {M : Matrix r d GaussRat}
    (ha : a.Holds i M) : c.Holds i (M * Matrix.fromCols 1 0) := by
  obtain ⟨C,t,k,h₁,h₂⟩ := ha
  refine ⟨C,t,f.comp k, ?_, fun he x => ?_⟩
  · rw [c.frame.pull_mul, Framed.Splits.pull_fst h.frame, ← Framed.map_pull, h₁, Framed.map_comp]
  · rw [AlgHom.comp_apply, h.act₁, h.act₁, h₂ he]

lemma Mix.holds₂ [DecidableEq e] (h : a.Mix b c f g) {M : Matrix r e GaussRat}
    (ha : b.Holds i M) : c.Holds i (M * Matrix.fromCols 0 1) := by
  obtain ⟨C,t,k,h₁,h₂⟩ := ha
  refine ⟨C,t,g.comp k, ?_, fun he x => ?_⟩
  · rw [c.frame.pull_mul, Framed.Splits.pull_snd h.frame, ← Framed.map_pull, h₁, Framed.map_comp]
  · rw [AlgHom.comp_apply, h.act₂, h.act₂, h₂ he]

end Instrument

namespace Roll

variable [SecondCountableTopology T.K] {w : B.pool.Word}
variable (R : Roll a w)

/-- Single-position subalgebra. -/
def localize (i : Fin n) : Subalgebra B.k (sheet L n w) where
  carrier := {x | ∀ ⦃p q⦄, p i = q i → R.read p x = R.read q x}
  add_mem' hx hy _ _ he := by rw [map_add,map_add,hx he,hy he]
  mul_mem' hx hy _ _ he := by rw [map_mul,map_mul,hx he,hy he]
  algebraMap_mem' x _ _ _ := by rw [AlgHom.commutes,AlgHom.commutes]

private lemma unit {i : Fin n} (x : R.localize i) (h : IsUnit x.val) : IsUnit x := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  have yy : y ∈ R.localize i := by
    intro p q he
    apply (h.map (R.read p)).mul_left_cancel
    rw [← map_mul, hy, x.property he, ← map_mul, hy, map_one, map_one]
  exact isUnit_iff_exists_inv.mpr ⟨⟨y, yy⟩, Subtype.ext hy⟩

theorem coordinates [Division.Laws] (h : Tuned A a α z) {i : Fin n}
    {M : Matrix r d GaussRat} (ha : a.Holds i M) :
    ∃ (t : Framed B.k r (R.localize i)) (u : R.localize i),
      t.map (R.localize i).val = (a.frame.pull M).map R.ink ∧
      u.val = R.ink z ∧
      (∀ p {W V} (s : Division.Arrow W V),
        (a.atPose p).gauge.op (Division.pull M s) =
          KEnd.hom (R.read p (t.eval s).val)) ∧
      ∀ {W V m} (s : Fin m → Division.Arrow W V),
        (∀ (C : CommAlgCat.{0} B.k) (v : Framed B.k r C),
          Ideal.span (Set.range (fun j => v.eval (s j))) = ⊤) →
        IsUnit (∑ j, u ^ j.val * t.eval (s j)) := by
  obtain ⟨C,t,f,hf,act⟩ := ha
  let g := (R.ink.comp f).codRestrict (R.localize i) (fun x p q he => by
    simp only [AlgHom.comp_apply, ink_eq, act he])
  have hu : R.ink z ∈ R.localize i := fun p q _ => by rw [ink_eq,ink_eq,h.act p q]
  refine ⟨t.map g, ⟨R.ink z, hu⟩, by rw [hf]; rfl, rfl, ?_, ?_⟩
  · intro p W V s
    rw [h.good.reads, ← Framed.eval_pull, hf]
    dsimp only
    rw [← R.ink_eq]
    rfl
  · intro W V m s hs
    apply R.unit
    change IsUnit ((R.localize i).val _)
    rw [map_sum]
    simp only [map_mul,map_pow]
    have hv := (h.pivot M s hs).map R.ink
    simp only [hf,map_sum,map_mul,map_pow] at hv
    exact hv

end Roll
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
