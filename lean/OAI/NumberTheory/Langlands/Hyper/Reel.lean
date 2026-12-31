module

public import OAI.NumberTheory.Langlands.Hyper.DGA
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Pi

/-!
# Stabilized graded algebras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k] {I : Type} [LinearOrder I]

/-- Transition system. The algebras of interest are subalgebras of larger
graded algebras. -/
structure Reel (k : Type) [Field k] {I : Type} [LinearOrder I] (A : I → Type*)
    [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] where
  signed (i) : Signed k (A i)
  sub (i) : Subalgebra k (A i)
  f {i j} (h : i ≤ j) : (signed j).Hom (signed i)
  mem {i j} (h : i ≤ j) {x} : x ∈ sub j → f h x ∈ sub i
  id (i x) : f (le_refl i) x = x
  comp {i j l} (h : i ≤ j) (g : j ≤ l) (x) : f h (f g x) = f (h.trans g) x

namespace Reel
variable {A : I → Type*} [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] (r : Reel k A)

/-- Homogeneous compatible series. -/
structure Part (m : ℤ) (x : ∀ i, A i) : Prop where
  mem (i) : x i ∈ r.sub i
  homog (i) : (r.signed i).Homog m (x i)
  compat {i j} (h : i ≤ j) : r.f h (x j) = x i

inductive Finite : (∀ i, A i) → Prop
  | part {m x} (hx : r.Part m x) : Finite x
  | add {x y} (hx : Finite x) (hy : Finite y) : Finite (x+y)

lemma part_one : r.Part 0 1 :=
  ⟨fun _ => one_mem _, fun _ => (r.signed _).homog_one, fun _ => map_one _⟩

variable {r} {m n : ℤ} {x y : ∀ i, A i}

lemma Part.mul (hx : r.Part m x) (hy : r.Part n y) : r.Part (m+n) (x*y) :=
  ⟨fun i => mul_mem (hx.mem i) (hy.mem i),
    fun i => (r.signed i).homog_mul (hx.homog i) (hy.homog i),
    fun h => by rw [Pi.mul_apply, map_mul, hx.compat h, hy.compat h, Pi.mul_apply]⟩

lemma Part.smul (hx : r.Part m x) (c : k) : r.Part m (c • x) :=
  ⟨fun i => Subalgebra.smul_mem _ (hx.mem i) _,
    fun i => ((r.signed i).piece m).smul_mem _ (hx.homog i),
    fun h => by rw [Pi.smul_apply, map_smul, hx.compat h, Pi.smul_apply]⟩

lemma Finite.mul (hx : r.Finite x) (hy : r.Finite y) : r.Finite (x*y) := by
  induction hx with
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | part hx =>
    induction hy with
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | part hy => exact .part (hx.mul hy)

variable (r)

def series : Subalgebra k (∀ i, A i) where
  carrier := {x | r.Finite x}
  one_mem' := .part r.part_one
  add_mem' := Finite.add
  mul_mem' := Finite.mul
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact .part (r.part_one.smul c)

lemma mem_series : x ∈ r.series ↔ r.Finite x := Iff.rfl

lemma sub_mem (x : r.series) (i) : x.val i ∈ r.sub i := by
  obtain ⟨x,hx⟩ := x
  change r.Finite x at hx
  induction hx with
  | part h => exact h.mem i
  | add _ _ hx hy => exact add_mem hx hy

lemma compat (x : r.series) {i j} (h : i ≤ j) : r.f h (x.val j) = x.val i := by
  obtain ⟨x,hx⟩ := x
  change r.Finite x at hx
  induction hx with
  | part hx => exact hx.compat h
  | add _ _ hx hy => exact (map_add _ _ _).trans (congrArg₂ _ hx hy)

def spin (t : kˣ) : (∀ i, A i) →ₗ[k] (∀ i, A i) where
  toFun x i := (r.signed i).scale t (x i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

lemma Part.spin {r : Reel k A} (hx : r.Part m x) (t) :
    r.spin t x = (t:k)^m • x := funext fun i => hx.homog i t

lemma spin_mem (t) (hx : x ∈ r.series) : r.spin t x ∈ r.series := by
  change r.Finite x at hx
  induction hx with
  | part hx => rw [hx.spin]; exact .part (hx.smul _)
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

def gr : Grade k r.series where
  scale t := ((r.spin t).restrict (fun _ => r.spin_mem t) : r.series.toSubmodule →ₗ[k] r.series.toSubmodule)
  spanning _ hom add := by
    rintro ⟨x,hx⟩
    change r.Finite x at hx
    induction hx with
    | part hx => exact hom _ _ (fun t => Subtype.ext (hx.spin t))
    | add _ _ hx hy => exact add _ _ hx hy

lemma homog_iff {x : r.series} :
    r.gr.Homog m x ↔ ∀ i, (r.signed i).Homog m (x.val i) :=
  ⟨fun h i t => congrFun (congrArg Subtype.val (h t)) i,
    fun h t => Subtype.ext (funext fun i => h i t)⟩

def structureMap : Signed k r.series where
  toGrade := r.gr
  homog_one := r.homog_iff.mpr fun i => (r.signed i).homog_one
  mult _ _ _ := Subtype.ext (funext fun i => (r.signed i).mult _ _ _)
  comm hx _ := Subtype.ext (funext fun i => (r.signed i).comm (r.homog_iff.mp hx i) _)

def eval (i) : r.structureMap.Hom (r.signed i) where
  toAlgHom := (Pi.evalAlgHom k A i).comp r.series.val
  degree := Grade.degree_zero_iff.mpr fun _ _ => rfl

lemma ext {x y : r.series} (h : ∀ i, r.eval i x = r.eval i y) :
    x = y := Subtype.ext (funext h)

/-- Image in ambient grade m is the stable value, provided transitions
to i have stabilized. -/
lemma bij (i) (s : ∀ j (h : i ≤ j), Set.BijOn (r.f h)
    {x | x ∈ r.sub j ∧ (r.signed j).Homog m x}
    {x | x ∈ r.sub i ∧ (r.signed i).Homog m x}) :
    Set.BijOn (r.eval i) {x | r.gr.Homog m x}
      {x | x ∈ r.sub i ∧ (r.signed i).Homog m x} := by
  refine ⟨fun x hx => ⟨r.sub_mem x _, r.homog_iff.mp hx _⟩, ?_, ?_⟩
  · intro x hx y hy e
    refine Subtype.ext (funext fun j => ?_)
    rcases le_total i j with h | h
    · apply (s j h).injOn ⟨r.sub_mem x _, r.homog_iff.mp hx _⟩
        ⟨r.sub_mem y _, r.homog_iff.mp hy _⟩
      rw [r.compat, r.compat]; exact e
    rw [← r.compat x h, ← r.compat y h]
    exact congrArg _ e
  · rintro x ⟨hx,hg⟩
    have lift (j) : ∃ y, y ∈ r.sub j ∧ (r.signed j).Homog m y ∧
        (∀ h : i ≤ j, r.f h y = x) ∧ (∀ h : j ≤ i, r.f h x = y) := by
      rcases lt_or_ge i j with h | h
      · obtain ⟨_,⟨hy,hh⟩,e⟩ := (s j h.le).surjOn ⟨hx,hg⟩
        exact ⟨_,hy,hh, fun _ => e, fun k => (h.not_ge k).elim⟩
      · refine ⟨_, r.mem h hx, (r.f h).homog hg, fun k => ?_, fun _ => rfl⟩
        rw [r.comp, r.id]
    choose y hy hg' hi hl using lift
    have part : r.Part m y := by
      refine ⟨hy, hg', ?_⟩
      intro j l h
      rcases le_total i j with hj | hj
      · apply (s j hj).injOn ⟨r.mem h (hy _), (r.f h).homog (hg' _)⟩ ⟨hy _, hg' _⟩
        rw [r.comp, hi, hi]
      rcases le_total i l with hl' | hl'
      · rw [← hl _ hj, ← hi _ hl', r.comp]
      rw [← hl _ hl', r.comp, hl]
    exact ⟨⟨y, .part part⟩, r.homog_iff.mpr hg',
      (hl i le_rfl).symm.trans (r.id i x)⟩

variable {B : Type*} [Ring B] [Algebra k B] {b : Signed k B}
  (u : ∀ i, b.Hom (r.signed i))
  (mem : ∀ i x, u i x ∈ r.sub i)
  (compat : ∀ i j (h : i ≤ j) x, r.f h (u j x) = u i x)

include mem compat in
def lift : b.Hom r.structureMap where
  toAlgHom := (AlgHom.pi (fun i => (u i).toAlgHom)).codRestrict r.series (by
    intro x
    induction x using b.induction with
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | homog _ _ hx =>
      exact .part ⟨fun i => mem i _, fun i => (u i).homog hx, fun h => compat _ _ h _⟩)
  degree := Grade.degree_zero_iff.mpr fun t x => Subtype.ext (funext fun i => (u i).scale t x)

lemma eval_lift (i x) : r.eval i (r.lift u mem compat x) = u i x := rfl

end Reel
end OAI.NumberTheory.Langlands.Hyper
