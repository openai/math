module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesPair
public import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.AG.Units

/-!
# Correspondences

Bivariant formulation of `cyc:correspondence`. For lists `u,v`, take operations
from the space of chains of type `u` into the incidence space of pairs of chains of
types `u,v` with common endpoints. An operation of cohomological degree `i` gives
a correspondence of cycle dimension `d_u - i` on the ordinary free approximations.

Use `Op.HasDegree` as a predicate, allowing the same composition and action laws to be
used independently of grading. There's no requirement that an arbitrary correspondence
encode only finitely many homogeneous components.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}

variable [BM (Space k)] [Biv (Space k)]

variable (p k u v) in
/-- Correspondences `u → v`. -/
abbrev Corr : Type 1 := Op (pair.fst p k u v)

namespace Corr
open chain

section
variable (f : chain p k u ⟶ chain p k v) (e : f ≫ ends .. = ends p k u)

include e in
def graphMap : chain p k u ⟶ pair p k u v :=
  pb.lift (𝟙 _) f (by rw [e, Category.id_comp])

include e in
/-- Graph correspondence. -/
def graph : Corr p k u v :=
  (Op.unit _).post (graphMap f e) rfl

lemma graph_degree : (graph f e).HasDegree 0 :=
  (Op.unit_degree _).post _
end

variable (p k u) in
/-- Diagonal. -/
def id : Corr p k u u := graph (𝟙 _) (Category.id_comp _)

lemma id_degree : (id p k u).HasDegree 0 := graph_degree ..

variable (p k u v w) in
def outer : pb (pair.fst p k v w) (pair.snd p k u v) ⟶ pair p k u w :=
  pb.lift (pb.snd .. ≫ pair.fst ..) (pb.fst .. ≫ pair.snd ..) (by
    rw [Category.assoc, Category.assoc, pair.condition, ← Category.assoc, ← pb.condition,
      Category.assoc, pair.condition])

/-- Composition, in diagrammatic order: first argument is the first arrow. -/
def thenCorr : Corr p k u v →ₗ[ℚ] Corr p k v w →ₗ[ℚ] Corr p k u w :=
  Op.bind (pair.snd ..) (outer ..) rfl

lemma thenCorr_degree {i j : ℤ} {α : Corr p k u v} {β : Corr p k v w}
    (ha : α.HasDegree i) (hb : β.HasDegree j) :
    (thenCorr α β).HasDegree (i+j) :=
  ha.bind _ (outer ..) (h := pair.fst p k u w) rfl hb

variable (p k u v w) in
def outRight : pb (pair.fst p k u v) (chain.left p k u w) ⟶ pair p k (u++w) (v++w) :=
  pair.lift (pb.snd ..)
    (append (pb.fst .. ≫ pair.snd ..) (pb.snd .. ≫ right ..) (by
      rw [Category.assoc, ← pair.condition_tgt, ← Category.assoc, pb.condition]
      rfl))
    (by rw [append_src, Category.assoc, ← pair.condition_src, ← Category.assoc, pb.condition]
        rfl)
    rfl

variable (p k u v w) in
def outLeft : pb (pair.fst p k u v) (chain.right p k w u) ⟶ pair p k (w++u) (w++v) :=
  pair.lift (pb.snd ..)
    (append (pb.snd .. ≫ left ..) (pb.fst .. ≫ pair.snd ..) (by
      symm
      rw [Category.assoc, ← pair.condition_src, ← Category.assoc, pb.condition]
      rfl))
    rfl
    (by rw [append_tgt, Category.assoc, ← pair.condition_tgt, ← Category.assoc, pb.condition]
        rfl)

variable (w) in
/-- Whisker (add an identity) on the right. -/
def right : Corr p k u v →ₗ[ℚ] Corr p k (u++w) (v++w) :=
  Op.route _ (outRight ..) rfl

variable (w) in
/-- Whisker on the left. -/
def left : Corr p k u v →ₗ[ℚ] Corr p k (w++u) (w++v) :=
  Op.route _ (outLeft ..) rfl

lemma right_degree {i : ℤ} {α : Corr p k u v} (ha : α.HasDegree i) :
    (right w α).HasDegree i := by
  unfold right
  exact Op.HasDegree.route _ _ _ ha

lemma left_degree {i : ℤ} {α : Corr p k u v} (ha : α.HasDegree i) :
    (left w α).HasDegree i := by
  unfold left
  exact Op.HasDegree.route _ _ _ ha

variable {s : List (Step n E)}

/-- Concatenation. -/
def tensor : Corr p k u v →ₗ[ℚ] Corr p k s w →ₗ[ℚ] Corr p k (u++s) (v++w) :=
  (thenCorr.comp (right s)).compl₂ (left v)

lemma tensor_apply (α : Corr p k u v) (β : Corr p k s w) :
    tensor α β = thenCorr (right _ α) (left _ β) := rfl

lemma tensor_degree {i j : ℤ} {α : Corr p k u v} {β : Corr p k s w}
    (ha : α.HasDegree i) (hb : β.HasDegree j) :
    (tensor α β).HasDegree (i+j) := by
  rw [tensor_apply]
  exact thenCorr_degree (right_degree ha) (left_degree hb)

/-- Transport by equalities of words. -/
def cast (h : u = s) (h' : v = w) :
    Corr p k u v ≃ₗ[ℚ] Corr p k s w := by
  subst s w
  exact LinearEquiv.refl ..

lemma cast_refl (α : Corr p k u v) : cast rfl rfl α = α := rfl

lemma cast_degree (h : u = s) (h' : v = w) {i : ℤ} {α : Corr p k u v}
    (ha : α.HasDegree i) : (cast h h' α).HasDegree i := by
  subst s w
  rwa [cast_refl]

end OAI.NumberTheory.Langlands.LatticeModifications.Corr
