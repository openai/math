module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BSS
public import OAI.NumberTheory.Transcendence.Modularity.LLC.BOL

/-!
# Label definition and uniqueness

The label records the q-part kernel of the marking on ordinary elliptic curves.
We define it by locally constant extension when possible. Outside the intended
scope (non-safe level or nonordinary locus), or if there were no such extension,
we return 1. Existence in scope is a separate proof.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith.Local

variable {q : Nat.Primes} {m : Lvl}

lemma Lvl.good_kBar : m.Good (kBar q) ↔ Safe q m :=
  good_iff_safe (by rw [CharP.cast_eq_zero]; exact not_isUnit_zero)

lemma Lvl.Safe.good_kBar (hm : Safe q m) : m.Good (kBar q) := Lvl.good_kBar.mpr hm

namespace Fiber

variable {k : Type} [Field k] [IsAlgClosed k] {S : Set (Fiber (X m) k)}

lemma exists_models_mem (hm : m.Good k) (hs : IsOpen S) (hn : S.Nonempty) :
    ∃ (x : (X m).pt k) (α : Mark m k), Models x α ∧ ofPt x ∈ S := by
  obtain ⟨x,hx,hy⟩ := exists_ofPt_mem ((dense_Y_base k m).inter_open_nonempty S hs hn)
    (hs.inter ((Y m).isOpen.preimage (fst (X m) k).continuous)).isLocallyClosed
  rw [Set.mem_preimage, fst_ofPt] at hy
  obtain ⟨α,ha⟩ := Models.exists_of_interior hm hy
  exact ⟨x,α,ha,hx⟩

lemma of_models (hm : m.Good k) (hs : IsOpen S) (P : S → Prop)
    (hc : IsClosed {x | P x})
    (h : ∀ (x : (X m).pt k) (α : Mark m k), Models x α → ∀ hx, P ⟨ofPt x,hx⟩) :
    ∀ x, P x := by
  intro x
  by_contra hn
  obtain ⟨u, α, hα, y, hy, he⟩ := exists_models_mem hm
    (hs.isOpenMap_subtype_val _ hc.isOpen_compl) ⟨x,x,hn,rfl⟩
  rcases y with ⟨_,hy'⟩
  cases he.symm
  exact hy (h u α hα hy')

lemma lc_of_models {A : Type*} (hm : m.Good k) (hs : IsOpen S)
    {f : S → A} (hf : IsLocallyConstant f) (P : A → Prop)
    (h : ∀ (x : (X m).pt k) (α : Mark m k), Models x α → ∀ hx, P (f ⟨ofPt x,hx⟩)) :
    ∀ x, P (f x) :=
  of_models hm hs _ (isOpen_compl_iff.mp (hf {a | ¬ P a})) h

end Fiber

open Matrix in
/-- Column testing label represented by k. -/
def OL.col0 (k : GLq.K q) : Col :=
  Col.single q ((GLq.integral q k).val *ᵥ Pi.single 0 1)

namespace StrataSpec

/-- Kernel label criterion for a partial function on the ordinary open. -/
structure IsLabel (f : ordinary q m → OL q (m.depth q)) : Prop where
  lc : IsLocallyConstant f
  col {x : (X m).pt (kBar q)} {α} (hx : Models x α)
    (ho : Fiber.ofPt x ∈ ordinary q m) (k : GLq.K q) :
    f ⟨Fiber.ofPt x, ho⟩ = k • (1 : OL q (m.depth q)) ↔ α.col (OL.col0 k) = 0

lemma IsLabel.unique {f g : ordinary q m → OL q (m.depth q)}
    (hf : IsLabel f) (hg : IsLabel g) (hm : Safe q m) : f = g := by
  apply funext
  refine Fiber.lc_of_models hm.good_kBar (isOpen_ordinary ..)
    (hf.lc.prodMk hg.lc) (fun z => z.1 = z.2) ?_
  intro x α hx ho
  obtain ⟨k,hk⟩ := MulAction.exists_smul_eq (GLq.K q) 1 (g ⟨Fiber.ofPt x,ho⟩)
  exact ((hf.col hx ho k).mpr ((hg.col hx ho k).mp hk.symm)).trans hk

lemma pickable (q : Nat.Primes) (m : Lvl) :
    ∃ f : ordinary q m → OL q (m.depth q), IsLocallyConstant f ∧
      ((Safe q m ∧ IsLabel f) ∨
        (¬ (Safe q m ∧ ∃ g : ordinary q m → _, IsLabel g)) ∧ ∀ x, f x = 1) := by
  by_cases h : Safe q m ∧ ∃ g : ordinary q m → _, IsLabel g
  · obtain ⟨hm,g,hg⟩ := h
    exact ⟨g,hg.lc,.inl ⟨hm,hg⟩⟩
  · exact ⟨_,IsLocallyConstant.const 1, .inr ⟨h,fun _ => rfl⟩⟩

opaque pickLabel (q : Nat.Primes) (m : Lvl) :
    {f : ordinary q m → OL q (m.depth q) // IsLocallyConstant f ∧
      ((Safe q m ∧ IsLabel f) ∨
        (¬ (Safe q m ∧ ∃ g : ordinary q m → _, IsLabel g)) ∧ ∀ x, f x = 1)} :=
  ⟨_, (pickable q m).choose_spec⟩

end StrataSpec

open StrataSpec

open Classical in
/-- Ordinary label, extended by 1. -/
def label (x : special q m) : OL q (m.depth q) :=
  if h : x ∈ ordinary q m then (pickLabel q m).val ⟨x,h⟩ else 1

/-- Ordinary label at a geometric point. -/
def lab (x : (X m).pt (kBar q)) : OL q (m.depth q) :=
  label (Fiber.ofPt x)

@[simp] lemma label_ofPt (x : (X m).pt (kBar q)) :
    label (Fiber.ofPt x) = lab x := rfl

lemma label_of_ss {x : special q m} (hx : x ∈ ss q m) : label x = 1 := by
  rw [label, dite_eq_right]
  exact fun h => h hx

lemma lab_of_isSS {x : (X m).pt (kBar q)} (hx : isSS x) : lab x = 1 :=
  label_of_ss ((ofPt_mem_ss _).mpr hx)

private lemma label_restrict :
    (ordinary q m).domRestrict label = (pickLabel q m).val := by
  funext x
  change label x.1 = _
  rw [label, dite_eq_left x.property]

lemma label_unsafe (x : special q m) (h : ¬ Safe q m) : label x = 1 := by
  rw [label]
  split
  · exact (((pickLabel q m).property.2).resolve_left (fun t => h t.1)).2 _
  · rfl

lemma label_locallyConstant (q : Nat.Primes) (m : Lvl) :
    IsLocallyConstant ((ordinary q m).domRestrict label) := by
  rw [label_restrict]
  exact (pickLabel q m).property.1

lemma open_label (S : Set (OL q (m.depth q))) :
    IsOpen (ordinary q m ∩ label ⁻¹' S) := by
  rw [← Subtype.image_preimage_val]
  exact (isOpen_ordinary ..).isOpenMap_subtype_val _ (label_locallyConstant q m S)

lemma isLabel_of_exists (hm : Safe q m) (h : ∃ f : ordinary q m → _, IsLabel f) :
    IsLabel ((ordinary q m).domRestrict label) := by
  rw [label_restrict]
  exact ((pickLabel q m).property.2.resolve_right (fun h' => h'.1 ⟨hm,h⟩)).2

end OAI.NumberTheory.Transcendence.Modularity.LLC
