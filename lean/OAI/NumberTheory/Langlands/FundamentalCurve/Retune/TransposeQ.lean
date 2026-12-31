module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.TRaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Sound

/-! Q-symbol comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune

open Analysis.Langlands
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

section
variable {K : Type*} [Field K] [NeZero (2 : K)]
  {A B C D : Type*}
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

lemma squareComp (p : A →ₗ[K] B) (q : B →ₗ[K] C) (x) :
    Square.map q (Square.map p x) = Square.map (q ∘ₗ p) x := by
  rw [Square.map_comp]; rfl

lemma squareCancel (f : A ≃ₗ[K] B) (x) :
    Square.map f.symm.toLinearMap (Square.map f.toLinearMap x) = x := by
  rw [squareComp]; simp [Square.map_id]

def squareEquiv (f : A ≃ₗ[K] B) : Square K A ≃ₗ[K] Square K B where
  toLinearMap := Square.map f.toLinearMap
  invFun := Square.map f.symm.toLinearMap
  left_inv := squareCancel f
  right_inv := squareCancel f.symm

lemma squareMap {f : A ≃ₗ[K] B} {g : C ≃ₗ[K] D}
    {p : A →ₗ[K] C} {q : B →ₗ[K] D} (h : ∀ x, g (p x) = q (f x)) (y) :
    squareEquiv g (Square.map p y) = Square.map q (squareEquiv f y) := by
  change Square.map g.toLinearMap _ = Square.map q (Square.map f.toLinearMap _)
  rw [squareComp, squareComp]
  have : g.toLinearMap ∘ₗ p = q ∘ₗ f.toLinearMap := LinearMap.ext h
  rw [this]

end

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
  [HaveOmega k] [HaveOmega l]
  (d : Deco (e.al R)) {d' : Deco (e.al S)} {f : R ⟶ S}
open Deco

def square : Square ℝ (e.deco d).O ≃ₗ[ℝ] Square ℝ d.O :=
  squareEquiv (t.forms d)

lemma square_sq (x) :
    t.square d (Square.sq ℝ x) = Square.sq ℝ (t.forms d x) :=
  Square.map_sq (t.forms d).toLinearMap _

variable {d} in
lemma square_natural (h : (e.deco d).Hom (e.deco d') f) (x) :
    t.square d' (Square.map (h.omap.restrictScalars ℝ) x) =
      Square.map ((e.deco_hom.mp h).omap.restrictScalars ℝ) (t.square d x) :=
  squareMap (t.forms_natural h) x

def matchQ : Match (qRaw k) (qRaw l) e.read (e.visit _) where
  change X := t.square X.data
  natural f x := t.square_natural (arrow_hom (e.read.map f)) x
  null := (map_eq_zero_iff _ (t.square _).injective).symm

def transposeQ : (e.deco d).QSym ≃ₗ[ℝ] d.QSym :=
  t.matchQ.equiv (booth d)

lemma transposeQ_qsym (x) :
    t.transposeQ d ((e.deco d).qsym x) = d.qsym (t.square d x) :=
  t.matchQ.equiv_π (booth d) x

variable {d} in
lemma transposeQ_natural (h : (e.deco d).Hom (e.deco d') f) (x) :
    t.transposeQ d' (h.qmap x) = (e.deco_hom.mp h).qmap (t.transposeQ d x) :=
  (t.matchQ.res_equiv (step h) x).symm

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
