module

public import OAI.NumberTheory.Langlands.Row.RowIso
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Limits of row systems

A `Row.Limit` interface describes how rows and their isomorphisms are
represented by sequences. It suffices for taking a limit of local metric
systems (`VLimit`). We can obtain such interface for fixed rows or for
the full ultrapower category.

Rows are represented strictly everywhere, allowing modification off
an ultrafilter-large set. Isomorphisms have representatives defined
almost everywhere.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Row
open Filter Topology

variable {ι : Type*} (u : Ultrafilter ι)
  (C : ι → Ac) [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  (D : Ac) [Tensor D] [Rows D]

/-- Representation interface for rows. -/
structure Limit where
  /-- Represents a row. -/
  Rep : (∀ i, Row (C i)) → Row D → Prop
  /-- At almost every coordinate the unique marked isomorphism represents e. -/
  Mark {A B : Row D} (e : A.Iso B) (i : ι) {x y : Row (C i)} : x.Iso y → Prop
  surj (A) : ∃ a, Rep a A
  rep_iff {a b A} (ha : Rep a A) : Rep b A ↔ ∀ᶠ i in u, a i = b i
  ae_same {a b A B} (ha : Rep a A) (hb : Rep b B) (h : A.Same B) :
    ∀ᶠ i in u, (a i).Same (b i)
  tendsto_ratio {a b A B} (ha : Rep a A) (hb : Rep b B) (h : A.Same B) :
    Tendsto (fun i => (a i).dim / (b i).dim) u (𝓝 (A.dim / B.dim))
  rep_one : Rep (fun _ => 1) 1
  rep_mul {a b A B} (ha : Rep a A) (hb : Rep b B) :
    Rep (fun i => a i * b i) (A * B)
  rep_sum {a b A B} (ha : Rep a A) (hb : Rep b B) (h : A.Same B)
      (g : ∀ i, (a i).Same (b i)) : Rep (fun i => (g i).sum) h.sum
  ae_mark {a b A B} (ha : Rep a A) (hb : Rep b B) (e : A.Iso B) :
    ∀ᶠ i in u, ∃! f : (a i).Iso (b i), Mark e i f
  mark_refl {a A} (ha : Rep a A) :
    ∀ᶠ i in u, Mark (.refl A) i (.refl (a i))
  mark_symm {a b A B} (ha : Rep a A) (hb : Rep b B) (e : A.Iso B) :
    ∀ᶠ i in u, ∀ f : (a i).Iso (b i), Mark e i f → Mark e.symm i f.symm
  mark_trans {a b x A B X} (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) (e : A.Iso B)
      (e' : B.Iso X) :
    ∀ᶠ i in u, ∀ f : (a i).Iso (b i), Mark e i f → ∀ f' : (b i).Iso (x i), Mark e' i f' →
      Mark (e.trans e') i (f.trans f')
  mark_mul {a b x y A B X Y} (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) (hy : Rep y Y)
      (e : A.Iso X) (e' : B.Iso Y) :
    ∀ᶠ i in u, ∀ f : (a i).Iso (x i), Mark e i f → ∀ f' : (b i).Iso (y i), Mark e' i f' →
      Mark (e.mul e') i (f.mul f')
  mark_sum {a b x y A B X Y} (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) (hy : Rep y Y)
      (e : A.Iso X) (e' : B.Iso Y) (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    ∀ᶠ i in u, ∀ f : (a i).Iso (x i), Mark e i f → ∀ f' : (b i).Iso (y i), Mark e' i f' →
      Mark (e.sum e' h) i (f.sum f' (g i))
  mark_sumAssoc {a b x A B X} (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) (h : A.Same B)
      (h' : B.Same X) (g : ∀ i, (a i).Same (b i)) (g' : ∀ i, (b i).Same (x i)) :
    ∀ᶠ i in u, Mark (.sumAssoc h h') i (.sumAssoc (g i) (g' i))
  mark_sumComm {a b A B} (ha : Rep a A) (hb : Rep b B) (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    ∀ᶠ i in u, Mark (.sumComm h) i (.sumComm (g i))
  mark_mulAssoc {a b x A B X} (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) :
    ∀ᶠ i in u, Mark (.mulAssoc A B X) i (.mulAssoc (a i) (b i) (x i))
  mark_mulComm {a b A B} (ha : Rep a A) (hb : Rep b B) :
    ∀ᶠ i in u, Mark (.mulComm A B) i (.mulComm (a i) (b i))
  mark_oneMul {a A} (ha : Rep a A) :
    ∀ᶠ i in u, Mark (.oneMul A) i (.oneMul (a i))
  mark_mulOne {a A} (ha : Rep a A) :
    ∀ᶠ i in u, Mark (.mulOne A) i (.mulOne (a i))
  mark_sumMul {a b x A B X} (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) (h : A.Same B)
      (g : ∀ i, (a i).Same (b i)) :
    ∀ᶠ i in u, Mark (.sumMul h X) i (.sumMul (g i) (x i))
  mark_mulSum {a b x A B X} (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) (h : B.Same X)
      (g : ∀ i, (b i).Same (x i)) :
    ∀ᶠ i in u, Mark (.mulSum A h) i (.mulSum (a i) (g i))
  mark_shear {a A} (ha : Rep a A) :
    ∀ᶠ i in u, Mark (.shear (.refl A) (aid _)) i (.shear (.refl (a i)) (aid _))

namespace Limit

variable {u C D} (R : Limit u C D)

/-- Fullness: every row family is allowed, in any normalization,
representation of isomorphisms is faithful,
and eventual isomorphisms of representatives induce isomorphisms of rows
(if dimensions agree). -/
structure Full : Prop where
  iso_ext {a b A B} (ha : R.Rep a A) (hb : R.Rep b B) {e e' : A.Iso B}
      (h : ∀ᶠ i in u, ∃ f : (a i).Iso (b i), R.Mark e i f ∧ R.Mark e' i f) : e = e'
  row_of (a : ∀ i, Row (C i)) (d : ℝ) (hd : 0 < d) : ∃ A, R.Rep a A ∧ A.dim = d
  iso_of {a b A B} (ha : R.Rep a A) (hb : R.Rep b B) (hd : A.dim = B.dim)
      (p : ∀ i, (a i).Iso (b i) → Prop) (hp : ∀ᶠ i in u, ∃ f, p i f) :
    ∃ e : A.Iso B, ∀ᶠ i in u, ∃ f, p i f ∧ R.Mark e i f

variable {A B : Row D} {a b : ∀ i, Row (C i)}

theorem Full.iso_of_strict {R : Limit u C D} (h : R.Full)
    (ha : R.Rep a A) (hb : R.Rep b B) (hd : A.dim = B.dim) (f : ∀ i, (a i).Iso (b i)) :
    ∃ e : A.Iso B, ∀ᶠ i in u, R.Mark e i (f i) := by
  simpa using h.iso_of ha hb hd (fun i g => g = f i) (.of_forall fun _ => ⟨_, rfl⟩)

/-- Choose representatives of matching grades. -/
theorem exists_same (ha : R.Rep a A) (h : A.Same B) :
    ∃ b, R.Rep b B ∧ ∀ i, (a i).Same (b i) := by
  classical
  obtain ⟨b, hb⟩ := R.surj B
  refine ⟨fun i => if (a i).Same (b i) then b i else a i, (R.rep_iff hb).mpr ?_, fun i => ?_⟩
  · filter_upwards [R.ae_same ha hb h] with i hi using (ite_eq_left hi).symm
  · dsimp only
    split <;> [assumption; rfl]

/-- Represent an isomorphism everywhere by adjusting the representative of the target. -/
theorem exists_iso (ha : R.Rep a A) (e : A.Iso B) :
    ∃ b, R.Rep b B ∧ ∃ f : ∀ i, (a i).Iso (b i), ∀ᶠ i in u, R.Mark e i (f i) := by
  classical
  obtain ⟨b, hb⟩ := R.surj B
  have h (i) : ∃ y, ∃ g : (a i).Iso y, (∃! f : (a i).Iso (b i), R.Mark e i f) →
      b i = y ∧ R.Mark e i g := by
    by_cases hi : ∃! f : (a i).Iso (b i), R.Mark e i f
    · obtain ⟨f, hf⟩ := hi.exists
      exact ⟨b i, f, fun _ => ⟨rfl, hf⟩⟩
    · exact ⟨_, .refl _, fun p => (hi p).elim⟩
  choose y g hg using h
  refine ⟨y, (R.rep_iff hb).mpr ?_, g, ?_⟩
  · exact (R.ae_mark ha hb e).mono fun i hi => (hg i hi).1
  · exact (R.ae_mark ha hb e).mono fun i hi => (hg i hi).2

end Limit
end OAI.NumberTheory.Langlands.Row
