module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint
public import OAI.NumberTheory.Langlands.Tower.TiltFn
import OAI.NumberTheory.Langlands.Tower.AinfOps

/-!
# Analytic paints

Gates will have entries of this form, as functions on a motion tower.
The p component comes as a finite sum of constant-times-analytic tensors;
thus e.g. a micro experiment can expand into an analytic matrix in a basis
after reducing to a finite height.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {D : Set (Cp p)}
variable (T : Tower (Cp p) D)

namespace Paint

variable {R : Type*} [CommRing R]

/-- Finite sums of pure, analytic tensor families. -/
inductive TensorAnalytic : (T.X → R ⊗[ℤ] AinfC p) → Prop
  | tmul (a : R) {b} (h : T.AinfFn b) : TensorAnalytic (fun x => a ⊗ₜ[ℤ] b x)
  | add {f g} : TensorAnalytic f → TensorAnalytic g → TensorAnalytic (fun x => f x + g x)

namespace TensorAnalytic

variable {T} {f g : T.X → R ⊗[ℤ] AinfC p}

lemma congr (hf : TensorAnalytic T f) (h : ∀ x, f x = g x) : TensorAnalytic T g :=
  funext h ▸ hf

lemma const (a : R ⊗[ℤ] AinfC p) : TensorAnalytic T (fun _ => a) := by
  induction a with
  | tmul => exact tmul _ (.const _)
  | add _ _ hx hy => exact hx.add hy

lemma mul (hf : TensorAnalytic T f) (hg : TensorAnalytic T g) :
    TensorAnalytic T (fun x => f x * g x) := by
  induction hf with
  | add _ _ hx hy => simpa only [add_mul] using hx.add hy
  | tmul a h =>
    induction hg with
    | add _ _ hx hy => simpa only [mul_add] using hx.add hy
    | tmul b k =>
      simpa only [Algebra.TensorProduct.tmul_mul_tmul] using tmul (a*b) (h.mul k)

end TensorAnalytic

variable {E : Type} [Field E] [NumberField E]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {d : ℕ} {S : Sheet E G d}

/-- Analytic paint: away component constant, p-component finite tensor. -/
structure Analytic (f : T.X → Paint p S) : Prop where
  away (x y : T.X) : Paint.away (f x) = Paint.away (f y)
  adic : TensorAnalytic T (fun x => Paint.adic (f x))

namespace Analytic

variable {T} {f g : T.X → Paint p S}

lemma const (a : Paint p S) : Analytic T (fun _ => a) :=
  ⟨fun _ _ => rfl, .const _⟩

lemma congr (hf : Analytic T f) (h : ∀ x, f x = g x) : Analytic T g :=
  funext h ▸ hf

lemma add (hf : Analytic T f) (hg : Analytic T g) : Analytic T (fun x => f x + g x) where
  away x y := by rw [map_add, map_add, hf.away x y, hg.away x y]
  adic := by simp only [map_add]; exact hf.adic.add hg.adic

lemma mul (hf : Analytic T f) (hg : Analytic T g) : Analytic T (fun x => f x * g x) where
  away x y := by rw [map_mul, map_mul, hf.away x y, hg.away x y]
  adic := by simp only [map_mul]; exact hf.adic.mul hg.adic

lemma neg (hf : Analytic T f) : Analytic T (fun x => -(f x)) :=
  ((const (-1)).mul hf).congr fun _ => neg_one_mul _

lemma sub (hf : Analytic T f) (hg : Analytic T g) : Analytic T (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} {s : Finset ι} {a : ι → T.X → Paint p S}
    (h : ∀ i ∈ s, Analytic T (a i)) : Analytic T (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (T := T) (0 : Paint p S))
  | @insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma of_map (y : T.X → (AinfC p →+* AinfC p)) (hy : ∀ b, T.AinfFn (fun x => y x b))
    (a : Paint p S) : Analytic T (fun x => map S (y x) a) where
  away x z := by rw [away_map, away_map]
  adic := by
    simp only [adic_map]
    induction Paint.adic a with
    | add _ _ hx hz => simp only [map_add]; exact hx.add hz
    | tmul => simp only [adicMap_tmul]; exact .tmul _ (hy _)

end Analytic
end Paint
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
