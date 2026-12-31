module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
public import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Packet category

Hom: passing matrices modulo zero-class matrices. We use two linear
maps:

* `rep`, a choice of passing representative for each morphism;
* `arrow`, taking the class of a passing matrix (linearly extended to
  the entire ambient space for convenience).

No compatibility with composition by `rep` or on non-passing matrices
is intended.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-- Model of a relative quotient, with section.
Here U and V are predicates (intended ℚ-linear spaces). -/
structure Cutout {E : Type} [AddCommGroup E] [Module ℚ E] (U V : E → Prop) where
  H : Type
  [add : AddCommGroup H]
  [mod : Module ℚ H]
  send : E →ₗ[ℚ] H
  take : H →ₗ[ℚ] E
  zero {x} : U x → (send x = 0 ↔ V x)
  take_mem (y) : U (take y)
  send_take (y) : send (take y) = y

attribute [instance] Cutout.add Cutout.mod

theorem exists_cutout {E : Type} [AddCommGroup E] [Module ℚ E] (U V : Submodule ℚ E) :
    Nonempty (Cutout (· ∈ U) (· ∈ V)) := by
  let W := V.comap U.subtype
  obtain ⟨g, hg⟩ := W.mkQ.exists_extend
  obtain ⟨s, hs⟩ := W.mkQ.exists_rightInverse_of_surjective W.range_mkQ
  refine ⟨⟨_, g, U.subtype.comp s, ?_, fun y => (s y).property, ?_⟩⟩
  · intro x hx
    have e : g x = W.mkQ ⟨x,hx⟩ := LinearMap.congr_fun hg ⟨x,hx⟩
    rw [e, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    rfl
  · exact LinearMap.congr_fun (by rw [← LinearMap.comp_assoc, hg, hs] :
      g.comp (U.subtype.comp s) = LinearMap.id)

open _root_.CategoryTheory

namespace Program

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {U : UFrame I}
  (P : Program M U D ι)

/-- The zero matrix is always passing. -/
theorem go_zero (b p q) : P.Go b p q 0 :=
  Go.zero (.refl _)

/-- Traffic submodule. -/
def traffic (b : Bool) (p q : Sheet M.N D) : Submodule ℚ (MX M p.box q.box) where
  carrier := {x | P.Go b p q x}
  zero_mem' := P.go_zero ..
  add_mem' := Go.add
  smul_mem' c _ := Go.smul c

section
variable {P} {b : Bool} {p q : Sheet M.N D} {x y : MX M p.box q.box}

theorem Go.neg (hx : P.Go b p q x) : P.Go b p q (-x) :=
  (P.traffic b p q).neg_mem hx

theorem Go.sub (hx : P.Go b p q x) (hy : P.Go b p q y) : P.Go b p q (x - y) :=
  (P.traffic b p q).sub_mem hx hy

theorem Go.congr (hx : P.Go b p q x) (h : x.Same U y) : P.Go b p q y := by
  simpa only [sub_sub_cancel] using hx.sub (Go.zero h.diff)

end

theorem go_sum {b p q} {α : Type*} (s : Finset α) (f : α → MX M _ _)
    (h : ∀ i ∈ s, P.Go b p q (f i)) : P.Go b p q (∑ i ∈ s, f i) :=
  (P.traffic b p q).sum_mem h

variable (p q r : P.Packet)

opaque cut : Cutout (P.Go false p.val q.val) (P.Go true p.val q.val) :=
  Classical.choice (exists_cutout (P.traffic false p.val q.val) (P.traffic true p.val q.val))

instance : Quiver P.Packet := ⟨fun p q => (P.cut p q).H⟩
instance : AddCommGroup (p ⟶ q) := (P.cut p q).add
instance : Module ℚ (p ⟶ q) := (P.cut p q).mod

/-- Arrow represented by a passing matrix. -/
def arrow : MX M p.val.box q.val.box →ₗ[ℚ] (p ⟶ q) := (P.cut p q).send

/-- A linear choice of representatives for arrows. -/
def rep {p q : P.Packet} : (p ⟶ q) →ₗ[ℚ] MX M p.val.box q.val.box :=
  (P.cut p q).take

theorem arrow_zero {x} (h : P.Go true p.val q.val x) : P.arrow p q x = 0 :=
  ((P.cut p q).zero h.soft).mpr h

/-- Eventual agreement implies agreement of arrows even without passing
assumptions. -/
theorem arrow_congr {x y} (h : MX.Same U x y) : P.arrow p q x = P.arrow p q y := by
  rw [← sub_eq_zero, ← map_sub]
  exact P.arrow_zero p q (.zero h.diff)

variable {p q r}

theorem arrow_zero_iff {x} (hx : P.Go false p.val q.val x) :
    P.arrow p q x = 0 ↔ P.Go true p.val q.val x :=
  (P.cut p q).zero hx

@[simp] theorem arrow_rep (f : p ⟶ q) : P.arrow p q (P.rep f) = f :=
  (P.cut p q).send_take _

theorem go_rep (f : p ⟶ q) : P.Go false p.val q.val (P.rep f) :=
  (P.cut p q).take_mem _

theorem go_rep_arrow_sub (p q) {x} (hx : P.Go false p.val q.val x) :
    P.Go true p.val q.val (P.rep (P.arrow p q x) - x) := by
  apply (P.arrow_zero_iff ((P.go_rep _).sub hx)).mp
  rw [map_sub, arrow_rep, sub_self]

instance : CategoryStruct P.Packet where
  id p := P.arrow p p (MX.id _ _)
  comp f g := P.arrow _ _ ((P.rep f).seq (P.rep g))

theorem comp_eq (f : p ⟶ q) (g : q ⟶ r) :
    f ≫ g = P.arrow _ _ ((P.rep f).seq (P.rep g)) := rfl

@[simp] theorem arrow_id (p) : P.arrow p p (MX.id _ _) = 𝟙 p := rfl

theorem arrow_comp {x y} (hx : P.Go false p.val q.val x) (hy : P.Go false q.val r.val y) :
    P.arrow p q x ≫ P.arrow q r y = P.arrow p r (x.seq y) := by
  rw [comp_eq]
  refine Eq.trans (b := P.arrow p r (x.seq (P.rep (P.arrow q r y)))) ?_ ?_
  · rw [← sub_eq_zero, ← map_sub, ← MX.sub_seq]
    exact P.arrow_zero p r (Go.seq q.ok (P.go_rep_arrow_sub _ _ hx) (P.go_rep _))
  · rw [← sub_eq_zero, ← map_sub, ← MX.seq_sub]
    exact P.arrow_zero p r (Go.seq q.ok hx (P.go_rep_arrow_sub _ _ hy))

instance : SmallCategory P.Packet where
  id_comp f := by
    rw [← arrow_id P, ← P.arrow_rep f, P.arrow_comp (.id _) (P.go_rep _), MX.id_seq]
  comp_id f := by
    rw [← arrow_id P, ← P.arrow_rep f, P.arrow_comp (P.go_rep _) (.id _), MX.seq_id]
  assoc {p q r s} f g h := by
    have a := P.go_rep f
    have b := P.go_rep g
    have c := P.go_rep h
    rw [← P.arrow_rep f, ← P.arrow_rep g, ← P.arrow_rep h,
      P.arrow_comp a b, P.arrow_comp b c, P.arrow_comp (Go.seq q.ok a b) c,
      P.arrow_comp a (Go.seq r.ok b c), MX.assoc]

instance : Preadditive P.Packet where
  add_comp := by intros; simp only [comp_eq, map_add, MX.add_seq]
  comp_add := by intros; simp only [comp_eq, map_add, MX.seq_add]

instance : Linear ℚ P.Packet where
  smul_comp := by intros; simp only [comp_eq, map_smul, MX.smul_seq]
  comp_smul := by intros; simp only [comp_eq, map_smul, MX.seq_smul]

end Program

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
