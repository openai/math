module

public import OAI.NumberTheory.Langlands.Hyper.Flags.Cells
public import OAI.NumberTheory.Langlands.Hyper.FreeD
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The diagram (col:diagram), all coefficients inside a common ambient dga
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper.Flags

variable {k : Type} [Field k] {B Q : Type*}
  [Ring B] [Algebra k B] [AddCommGroup Q] [Module k Q]
  {b : DGA k B} {g : Grade k Q}

open Finsupp

variable (g)

def copies : Grade k (ℕ →₀ Q) where
  scale t := lsum k fun i => lsingle i ∘ₗ g.scale t
  spanning P hom add x := by
    induction x using induction_linear with
    | zero => exact hom 0 _ Weight.zero
    | add _ _ hx hy => exact add _ _ hx hy
    | single i x =>
      change P (lsingle (R := k) i x)
      induction x using g.induction with
      | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
      | homog m x hx =>
        refine hom m _ fun t => ?_
        rw [lsingle_apply, lsum_single, LinearMap.comp_apply, hx, map_smul]
        rfl

lemma scale_single (t) (i) (x) :
    (copies g).scale t (single i x) = single i (g.scale t x) :=
  lsum_single ..

lemma degree_lsum {V : Type*} [AddCommGroup V] [Module k V] {v : Grade k V}
    {m} (f : ℕ → Q →ₗ[k] V) (hf : ∀ i, g.Degree v m (f i)) :
    (copies g).Degree v m (lsum k f) := by
  intro t x
  induction x using induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]
  | single => rw [lsum_single, scale_single, lsum_single, hf]

lemma degree_eval (i) : (copies g).Degree g 0 (lapply i) := by
  refine Grade.degree_zero_iff.mpr fun t x => ?_
  induction x using induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single =>
    rw [scale_single, lapply_apply, lapply_apply, single_apply, single_apply]
    split <;> simp

variable (b) [CharZero k]

/-- Free algebra on all copies. -/
abbrev W := Free b.toSigned (copies g)

abbrev sign : Signed k (W b g) := Free.signed ..

abbrev ι : b.toSigned.Hom (sign b g) := Free.incl ..

abbrev aug : (sign b g).Hom b.toSigned := Free.aug ..

lemma aug_ι (x) : aug b g (ι b g x) = x := Free.aug_base ..

lemma ι_inj : Function.Injective (ι b g) := (Function.LeftInverse.injective (aug_ι b g))

/-- Generators at a vertex. -/
abbrev u (i : ℕ) : Q →ₗ[k] W b g := Free.gen _ _ ∘ₗ lsingle i

lemma degree_u (i) : g.Degree (sign b g).toGrade 0 (u b g i) :=
  (Free.degree_gen _ _).comp (Grade.degree_zero_iff.mpr fun _ _ => scale_single ..)

@[elab_as_elim]
lemma induction {P : W b g → Prop} (x)
    (base : ∀ y, P (ι b g y))
    (gen : ∀ i y, P (u b g i y))
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y)) : P x := by
  refine Free.induction _ _ x base (fun y => ?_) mul add
  induction y using induction_linear with
  | zero =>
    rw [map_zero, ← map_zero (ι b g)]
    exact base _
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | single => exact gen ..

section

variable {A : Type*} [Ring A] [Algebra k A] {a : Signed k A}
  (h : b.toSigned.Hom a)
  (f : ℕ → Q →ₗ[k] A) (hf : ∀ i, g.Degree a.toGrade 0 (f i))

/-- Universal property (for a subset of generators, just assign zero on the rest;
uniqueness on the corresponding subalgebra is immediate by `Here` induction). -/
def lift : (sign b g).Hom a :=
  Free.lift h _ (degree_lsum g f hf)

lemma lift_ι (x) : lift b g h f hf (ι b g x) = h x := Free.lift_base ..

lemma lift_u (i x) : lift b g h f hf (u b g i x) = f i x :=
  (Free.lift_gen h _ (degree_lsum g f hf) _).trans (lsum_single ..)

end

variable {b g}

/-- Coefficients at a flag with carrier I. -/
inductive Here (I : Face) : W b g → Prop
  | base (x) : Here I (ι b g x)
  | gen {i} (hi : i ∈ I) (x) : Here I (u b g i x)
  | add {x y} : Here I x → Here I y → Here I (x+y)
  | mul {x y} : Here I x → Here I y → Here I (x*y)

namespace Here

variable {I J : Face} {x y : W b g}

lemma mono (hx : Here I x) (le : I ⊆ J) : Here J x := by
  induction hx with
  | base => exact .base _
  | gen hi => exact .gen (le hi) _
  | add _ _ hx hy => exact hx.add hy
  | mul _ _ hx hy => exact hx.mul hy

lemma zero : Here I (0 : W b g) := by
  rw [← map_zero (ι b g)]; exact .base _

lemma one : Here I (1 : W b g) := by
  rw [← map_one (ι b g)]; exact .base _

lemma smul (hx : Here I x) (z : k) : Here I (z • x) := by
  rw [Algebra.smul_def, ← AlgHomClass.commutes (ι b g) z]
  exact .mul (.base _) hx

lemma sub (hx : Here I x) (hy : Here I y) : Here I (x-y) := by
  rw [sub_eq_add_neg, ← neg_one_smul k y]
  exact hx.add (hy.smul _)

lemma scale (hx : Here I x) (t) : Here I ((sign b g).scale t x) := by
  induction hx with
  | base => rw [Signed.Hom.scale]; exact .base _
  | gen hi => rw [(degree_u b g _).eq]; exact .gen hi _
  | add _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul _ _ hx hy => rw [(sign b g).mult]; exact hx.mul hy

lemma root (hx : Here ∅ x) : ι b g (aug b g x) = x := by
  induction hx with
  | base => rw [aug_ι]
  | gen hi => simp at hi
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul _ _ hx hy => rw [map_mul, map_mul, hx, hy]

end Here

/-- Differential rule for all copies. -/
def assign (r : ℕ → Attach b g) : Attach b (copies g) where
  d := lsum k fun i => (r i).d
  degree := degree_lsum g _ fun i => (r i).degree
  closed x := by
    induction x using induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | single i => rw [lsum_single, (r i).closed]

variable (r : ℕ → Attach b g)

/-- The dga. We allow even a different rule at each copy. -/
abbrev algebra : DGA k (W b g) := (assign r).dga

abbrev d : W b g →ₗ[k] W b g := (algebra r).d

lemma d_ι (x) : d r (ι b g x) = ι b g (b.d x) :=
  (assign r).d_base _

lemma d_u (i x) : d r (u b g i x) = ι b g ((r i).d x) :=
  ((assign r).d_gen _).trans (congrArg (ι b g) (lsum_single ..))

lemma d_mul (x y) : d r (x*y) = d r x * y + (sign b g).par x * d r y :=
  (algebra r).leibniz x y

lemma dd (x) : d r (d r x) = 0 := (algebra r).dd x

lemma Here.diff {I} {x : W b g} (hx : Here I x) : Here I (d r x) := by
  induction hx with
  | base => rw [d_ι]; exact .base _
  | gen => rw [d_u]; exact .base _
  | add _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul h k hx hy =>
    rw [d_mul]
    exact .add (hx.mul k) ((h.scale _).mul hy)

/-- Supported and homogeneous. -/
structure Value (I : Face) (m : ℤ) (x : W b g) : Prop where
  here : Here I x
  hom : (sign b g).Homog m x

namespace Value

variable {I J : Face} {m n : ℤ} {x y : W b g}

lemma mono (hx : Value I m x) (le : I ⊆ J) : Value J m x :=
  ⟨hx.here.mono le, hx.hom⟩

lemma zero : Value I m (0 : W b g) := ⟨.zero, Weight.zero⟩

lemma base {z} (hz : b.Homog m z) : Value I m (ι b g z) :=
  ⟨.base _, (ι b g).homog hz⟩

lemma gen {z} (hz : g.Homog m z) {i} (hi : i ∈ I) : Value I m (u b g i z) :=
  ⟨.gen hi _, (degree_u b g i).pres hz⟩

lemma add (hx : Value I m x) (hy : Value I m y) : Value I m (x+y) :=
  ⟨hx.here.add hy.here, hx.hom.add hy.hom⟩

lemma smul (hx : Value I m x) (z : k) : Value I m (z • x) :=
  ⟨hx.here.smul z, hx.hom.smul z⟩

lemma sub (hx : Value I m x) (hy : Value I m y) : Value I m (x-y) :=
  ⟨hx.here.sub hy.here, ((sign b g).piece m).sub_mem hx.hom hy.hom⟩

lemma mul (hx : Value I m x) (hy : Value I n y) : Value I (m+n) (x*y) :=
  ⟨hx.here.mul hy.here, (sign b g).homog_mul hx.hom hy.hom⟩

lemma diff (hx : Value I m x) : Value I (m+1) (d r x) :=
  ⟨hx.here.diff r, (algebra r).degree_d.homog hx.hom⟩

variable (b g) in
def space (I : Face) (m : ℤ) : Submodule k (W b g) where
  carrier := {x | Value I m x}
  zero_mem' := zero
  add_mem' := add
  smul_mem' z _ hx := smul hx z

end Value
end OAI.NumberTheory.Langlands.Hyper.Flags
