module

public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Function-valued cocycles

Degree-one Shapiro computations on the
nose. We need a lifting criterion through coefficient change. Also used to
compute cocycles with permutation coefficients over finite fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Function MulAction

variable {G X A B : Type*} [Group G] [MulAction G X]
  [AddCommGroup A] [AddCommGroup B]

/-- Cocycles valued in functions, with trivial action on coefficients. -/
def FunctionCocycle (z : G → X → A) : Prop :=
  ∀ g h x, z (g * h) x = z g x + z h (g⁻¹ • x)

namespace FunctionCocycle

lemma coboundary (a : X → A) :
    FunctionCocycle (fun (g : G) x => a (g⁻¹ • x) - a x) := by
  intro g h x
  dsimp only
  rw [mul_inv_rev,mul_smul, add_comm,sub_add_sub_cancel]

variable {z z' : G → X → A} (h : FunctionCocycle z)

include h

lemma add (h' : FunctionCocycle z') : FunctionCocycle (z + z') := by
  intro g k x
  simp only [Pi.add_apply,h _ _ _,h' _ _ _]
  exact add_add_add_comm ..

lemma sub (h' : FunctionCocycle z') : FunctionCocycle (z - z') := by
  intro g k x
  simp only [Pi.sub_apply,h _ _ _,h' _ _ _]
  exact add_sub_add_comm ..

lemma map (f : A →+ B) : FunctionCocycle (fun g x => f (z g x)) := by
  intro g k x
  dsimp only
  rw [h g k x,map_add]

lemma one (x) : z 1 x = 0 := by simpa using (h 1 1 x).symm

lemma eval_mul (x : X) (g k : G) (hg : g ∈ stabilizer G x) :
    z (g * k) x = z g x + z k x := by
  rw [h g k x, mem_stabilizer_iff.mp (inv_mem hg)]

/-- Change-of-point on stabilizers. -/
lemma eval_conj (x : X) (g k : G) (hg : g • x = x) :
    z (k * g * k⁻¹) (k • x) = z g x := by
  have hk : k * g * k⁻¹ ∈ stabilizer G (k • x) := by
    simp only [mem_stabilizer_iff,mul_smul,inv_smul_smul,hg]
  have e := h.eval_mul _ _ k hk
  rw [inv_mul_cancel_right, h k g _, inv_smul_smul, add_comm, add_left_inj] at e
  exact e.symm

omit h in
private lemma exists_choice : ∃ r : X → X, (∀ x, ∃ g : G, g • x = r x) ∧
    ∀ (g : G) x, r (g • x) = r x := by
  let q := Quotient.mk (orbitRel G X)
  exact ⟨fun x => (q x).out, fun x => Quotient.exact (Quotient.out_eq (q x)),
    fun g x => congrArg Quotient.out (Quotient.sound ⟨g,rfl⟩)⟩

lemma exists_coboundary (hv : ∀ x g, g • x = x → z g x = 0) :
    ∃ a : X → A, ∀ g x, z g x = a (g⁻¹ • x) - a x := by
  obtain ⟨r,hr,he⟩ := exists_choice (G := G) (X := X)
  choose t ht using hr
  refine ⟨fun x => z (t x) (r x), fun g x => ?_⟩
  let y := g⁻¹ • x
  have htg : (t x * g) • y = r x := by
    simp only [y,mul_smul,smul_inv_smul,ht]
  have hd : ((t x * g)⁻¹ * t y) • y = y := by
    rw [mul_smul,ht,he,← htg,inv_smul_smul]
  have e := h (t x * g) ((t x * g)⁻¹ * t y) (r x)
  rw [mul_inv_cancel_left, h _ _ _, (inv_smul_eq_iff.mpr (ht x).symm),
      (inv_smul_eq_iff.mpr htg.symm), hv y _ hd, add_zero] at e
  dsimp only
  rw [he,e,add_sub_cancel_left]

omit h

/-- Given a representative assignment and homomorphisms on stabilizers,
we can induce them (read at each representative) into a cocycle whose
stabilizer evaluations elsewhere are the corresponding conjugates.
The values of χ outside stabilizers don't matter. -/
lemma exists_induce (r : X → X) (hr : ∀ (g : G) x, r (g • x) = r x)
    (t : X → G) (ht : ∀ x, t x • x = r x)
    (χ : X → G → A)
    (hχ : ∀ x g k, g • r x = r x → k • r x = r x →
      χ (r x) (g * k) = χ (r x) g + χ (r x) k) :
    ∃ z : G → X → A, FunctionCocycle z ∧
      ∀ x g, g • x = x → z g x = χ (r x) (t x * g * (t x)⁻¹) := by
  have he (g : G) x : (t x * g * (t (g⁻¹ • x))⁻¹) • r x = r x := by
    have e : (t (g⁻¹ • x))⁻¹ • r x = g⁻¹ • x :=
      inv_smul_eq_iff.mpr (by rw [ht,hr])
    rw [mul_smul,e,mul_smul,smul_inv_smul,ht]
  refine ⟨fun g x => χ (r x) (t x * g * (t (g⁻¹ • x))⁻¹), ?_,?_⟩
  · intro g k x
    dsimp only
    rw [mul_inv_rev,mul_smul,hr, ← hχ _ _ _ (he ..) (by simpa [hr] using he k (g⁻¹ • x))]
    simp [mul_assoc]
  intro x g hg
  dsimp only
  rw [inv_smul_eq_iff.mpr hg.symm]

include h in
lemma exists_lift (f : B →+ A) (hf : Surjective f)
    (N : Subgroup G) [N.Normal] (hn : ∀ g ∈ N, ∀ x : X, g • x = x)
    (hl : ∀ x : X, ∃ χ : G → B,
      (∀ g k, g • x = x → k • x = x → χ (g * k) = χ g + χ k) ∧
      (∀ g, g • x = x → f (χ g) = z g x) ∧ ∀ g ∈ N, χ g = 0) :
    ∃ y : G → X → B, FunctionCocycle y ∧ (∀ g x, f (y g x) = z g x) ∧
      ∀ g ∈ N, ∀ x, y g x = 0 := by
  choose χ hmul hpow hzero using hl
  obtain ⟨r,h',hr⟩ := exists_choice (G := G) (X := X)
  choose t ht using h'
  obtain ⟨w, hw, he⟩ := exists_induce r hr t ht χ (fun x => hmul (r x))
  have hfix (x : X) (g) (hg : g • x = x) : f (w g x) = z g x := by
    rw [he x g hg, ← ht, hpow, h.eval_conj x g (t x) hg]
    rw [mul_smul,inv_smul_smul,mul_smul,hg]
  obtain ⟨a,ha⟩ := (h.sub (hw.map f)).exists_coboundary (fun x g hg =>
    sub_eq_zero.mpr (hfix x g hg).symm)
  choose b hb using fun x => hf (a x)
  refine ⟨_, hw.add (coboundary b), ?_, ?_⟩
  · intro g x
    dsimp only [Pi.add_apply]
    rw [map_add,map_sub,hb,hb,← ha g x,Pi.sub_apply,Pi.sub_apply,add_sub_cancel]
  · intro g hg x
    dsimp only [Pi.add_apply]
    rw [he x g (hn g hg x), hn _ (inv_mem hg),sub_self,add_zero]
    exact hzero _ _ (Subgroup.Normal.conj_mem inferInstance _ hg _)

end FunctionCocycle
end OAI.NumberTheory.Transcendence.Arith
