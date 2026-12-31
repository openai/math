module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Permute
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct

/-!
# Reading an analytic shear of a stack-window
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread
open MT EN

variable {p : ℕ} [Fact p.Prime] {Ω : Type}

def Reads (R : Subalgebra (Cp p) (Ω → Cp p)) (τ : Ω → ℝ)
    (f : Ω → Ball p 1) : Prop :=
  ∃ g : Ω → Whole p, (fun i => (g i : Cp p)) ∈ R ∧
    ∀ i, 0 < τ i → Ball.proj p 1 (g i) = f i

def ReadsStack (R : Subalgebra (Cp p) (Ω → Cp p)) (τ : Ω → ℝ) {l : ℕ}
    (f : Ω → Stack p l (Ball p 1)) : Prop :=
  ∀ k, Reads R τ (fun i => (f i).coeff k)

class RollerAPI : Prop where
  shear {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
      {G : Geo finiteKit} [Control G] [Split G] {Ω : Type} {J : JensenTest Ω}
      {R : Subalgebra (Cp p) (Ω → Cp p)}
      (X : Input T G) (r : T.Rated) (j : JAction G J.h) (hj : X.Permute J R j)
      {τ} (hτ : J.Scale τ) (A : Sample p 1) (l : ℕ)
      (hw : (l + 2 : ℝ) * Real.log p ≤ A.width)
      {s h : ℝ} (hh : 0 ≤ h)
      (he : h * Real.exp (-s) * (p:ℝ)^l ≤ Real.log p / 2)
      {g} (hg : Mask g (Set.Ico s (s + Real.log p))) (ht : TopLE g h)
      (B : AL) (f : Ω → B →+ Stack p l A)
      (hf : ∀ x, ReadsStack R τ (fun i => Stack.map p l A.embed (f i x)))
      (e : Ω → Lab.Gate
        ((labOf (Stack p l A)).lab.prod B.lab) ((labOf (Stack p l A)).lab.prod B.lab))
      (eqn : ∀ i y x, e i (y,x) = (y + f i x, x)) :
    j.good (fun i => push (e i).symm
      (((makeOptic X).stack A l (τ i • g)).state ⊗ₑ 0))


variable {R : Subalgebra (Cp p) (Ω → Cp p)} {τ : Ω → ℝ}

namespace Reads

variable {f g : Ω → Ball p 1}

lemma congr' (hf : Reads R τ f) (h : ∀ i, 0 < τ i → f i = g i) :
    Reads R τ g := by
  obtain ⟨f',hf,e⟩ := hf
  exact ⟨_,hf,fun i hi => (e i hi).trans (h i hi)⟩

lemma const (x : Ball p 1) : Reads R τ (fun _ => x) := by
  obtain ⟨a,rfl⟩ := Ball.surj p 1 x
  exact ⟨fun _ => a, R.algebraMap_mem a, fun _ _ => rfl⟩

lemma add (hf : Reads R τ f) (hg : Reads R τ g) : Reads R τ (fun i => f i + g i) := by
  obtain ⟨f',hf,e⟩ := hf
  obtain ⟨g',hg,e'⟩ := hg
  exact ⟨fun i => f' i + g' i, R.add_mem hf hg, fun i hi =>
    by rw [map_add, e i hi, e' i hi]⟩

lemma neg (hf : Reads R τ f) : Reads R τ (fun i => -f i) := by
  obtain ⟨f',hf,e⟩ := hf
  exact ⟨fun i => -f' i, R.neg_mem hf, fun i hi => by rw [map_neg, e i hi]⟩

lemma mul (hf : Reads R τ f) (hg : Reads R τ g) : Reads R τ (fun i => f i * g i) := by
  obtain ⟨f',hf,e⟩ := hf
  obtain ⟨g',hg,e'⟩ := hg
  exact ⟨fun i => f' i * g' i, R.mul_mem hf hg, fun i hi =>
    by rw [map_mul, e i hi, e' i hi]⟩

variable (R τ)

def ring : Subring (Ω → Ball p 1) where
  carrier := {f | Reads R τ f}
  zero_mem' := const _
  one_mem' := const _
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul

def eval (i : Ω) : ring R τ →+* Ball p 1 :=
  (Pi.evalRingHom _ i).comp (ring R τ).subtype

end Reads

namespace ReadsStack

variable {l : ℕ} {f g : Ω → Stack p l (Ball p 1)}

lemma congr' (hf : ReadsStack R τ f) (h : ∀ i, 0 < τ i → f i = g i) :
    ReadsStack R τ g :=
  fun k => (hf k).congr' (fun i hi => by rw [h i hi])

lemma const (x : Stack p l (Ball p 1)) : ReadsStack R τ (fun _ => x) :=
  fun _ => Reads.const _

lemma teich {f} (hf : Reads R τ f) :
    ReadsStack R τ (fun i => Stack.teich p l (f i)) := by
  intro k
  simp only [Stack.coeff_teich]
  split
  · exact hf
  exact Reads.const _

lemma iff_eval : ReadsStack R τ f ↔
    ∃ x : Stack p l (Reads.ring R τ),
      ∀ i, Stack.map p l (Reads.eval R τ i) x = f i := by
  constructor
  · intro h
    refine ⟨Stack.mk p (fun k => ⟨_,h k⟩), fun i => Stack.ext fun k => ?_⟩
    rw [Stack.coeff_map, Stack.coeff_mk]
    rfl
  · rintro ⟨x,hx⟩ k
    simp only [← hx, Stack.coeff_map]
    exact (x.coeff k).prop

lemma add (hf : ReadsStack R τ f) (hg : ReadsStack R τ g) :
    ReadsStack R τ (fun i => f i + g i) := by
  obtain ⟨x,e⟩ := iff_eval.mp hf
  obtain ⟨y,e'⟩ := iff_eval.mp hg
  exact iff_eval.mpr ⟨x + y, fun i => by rw [map_add,e,e']⟩

lemma mul (hf : ReadsStack R τ f) (hg : ReadsStack R τ g) :
    ReadsStack R τ (fun i => f i * g i) := by
  obtain ⟨x,e⟩ := iff_eval.mp hf
  obtain ⟨y,e'⟩ := iff_eval.mp hg
  exact iff_eval.mpr ⟨x * y, fun i => by rw [map_mul,e,e']⟩

lemma neg (hf : ReadsStack R τ f) : ReadsStack R τ (fun i => -f i) := by
  obtain ⟨x,e⟩ := iff_eval.mp hf
  exact iff_eval.mpr ⟨-x, fun i => by rw [map_neg,e]⟩

variable (R τ l)

def ring : Subring (Ω → Stack p l (Ball p 1)) where
  carrier := {f | ReadsStack R τ f}
  zero_mem' := const _
  one_mem' := const _
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul

end ReadsStack

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
