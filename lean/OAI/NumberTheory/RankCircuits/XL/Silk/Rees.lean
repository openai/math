module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Problem

/-! # Coordinates on an extended Rees ring -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

universe u
variable {F : Type u} [Field F]
variable {R m E P I S M : Span F} {X Y Z t a b c : F} {d r n : ℕ}

local notation "x" => (t ^ d * X)
local notation "y" => (t ^ d * Y)
local notation "z" => (t * Z)


/-- Extended Rees ring for the weighted generators. -/
structure Rees (R m E : Span F) (X Y Z t : F) (d r : ℕ) : Prop where
  surface : Surface R m
  petal : Petal R m (t ^ d * X) (t ^ d * Y) (t * Z) d r
  fresh : Fresh (frac R) t
  eqn : E = adj (adj (adj (adj R t) X) Y) Z

/-- Just the homogeneous relation. -/
def tied (R m : Span F) (X Y Z : F) (d r : ℕ) : Prop :=
  ∃ a b, UnitAt R a ∧ UnitAt R b ∧
    Y ^ r - a * X ^ r - b * Z ^ (d * r) ∈ m * knot R X Y Z d ^ r

namespace Rees
variable (h : Rees R m E X Y Z t d r)
include h

lemma point : Local R m := h.surface.point
lemma base : Box R := h.point.box

lemma box : Box E := h.eqn ▸ (((h.base.box_adj _).box_adj _).box_adj _).box_adj _

lemma gen_iff (s : Box S) : E ≤ S ↔
    R ≤ S ∧ t ∈ S ∧ X ∈ S ∧ Y ∈ S ∧ Z ∈ S := by
  have b₁ := h.base.box_adj t
  have b₂ := b₁.box_adj X
  have b₃ := b₂.box_adj Y
  simp only [h.eqn,b₃.adj_le s,b₂.adj_le s,b₁.adj_le s,h.base.adj_le s,and_assoc]

lemma gen : R ≤ E ∧ t ∈ E ∧ X ∈ E ∧ Y ∈ E ∧ Z ∈ E :=
  (h.gen_iff h.box).mp le_rfl

lemma le : R ≤ E := h.gen.1
lemma t_mem : t ∈ E := h.gen.2.1
lemma X_mem : X ∈ E := h.gen.2.2.1
lemma Y_mem : Y ∈ E := h.gen.2.2.2.1
lemma Z_mem : Z ∈ E := h.gen.2.2.2.2
lemma ne : t ≠ 0 := h.fresh.ne

lemma noeth : Noeth E E := by
  rw [h.eqn]
  have b₁ := h.base.box_adj t
  have b₂ := b₁.box_adj X
  exact (b₂.box_adj Y).noeth_adj (b₂.noeth_adj (b₁.noeth_adj
    (h.base.noeth_adj h.surface.noeth _) _) _) _

lemma vars : x ∈ m ∧ y ∈ m ∧ z ∈ m := by
  silk [h.base,h.petal.gen]

lemma center : m ≤ E * ⌜t⌝ := by
  silk [h.gen,h.box,h.petal.gen,h.petal.dp]

lemma pocket : Pocket E (E * ⌜t⌝) := by silk [h.box,h.t_mem]

lemma knot_le : knot R X Y Z d ≤ E := by
  unfold knot
  silk [h.gen,h.box]

omit h in
lemma knot_scale :
    knot R x y z d = ⌜t ^ d⌝ * knot R X Y Z d := by
  rw [knot,knot,mul_pow]
  silk

lemma tied : Silk.tied R m X Y Z d r := by
  obtain ⟨a,b,ua,ub,q⟩ := h.petal.relation
  rw [knot_scale,mul_pow (atom _),←atom_pow] at q
  rw [mul_pow _ Y,mul_pow _ X,mul_pow _ Z, pow_mul t,
    mul_left_comm a,mul_left_comm b,←mul_sub,←mul_sub] at q
  exact ⟨a,b,ua,ub,by silk only [q,h.ne,((t ^ d) ^ r)⁻¹]⟩

local notation "B" => torus R t

lemma torus_unit : UnitAt B t := unit_torus h.base h.ne

lemma hi : E ≤ adj R t + B * m := by
  have b := box_torus h.base t
  have l := adj_le_torus R t
  have c := h.base.box_adj t
  have le := le_adj R t
  refine (h.gen_iff (by silk [h.point])).mpr ?_
  silk [h.vars,h.torus_unit,h.torus_unit.pow b d,h.base.mem_adj t]

lemma le_torus : E ≤ B := by
  silk [h.hi,h.point,adj_le_torus R t,Silk.le_torus R t,box_torus h.base t]

end Rees

end OAI.NumberTheory.RankCircuits.XL.Silk
