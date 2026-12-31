module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Pitman
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Ratchet
public import OAI.NumberTheory.Langlands.LatticeModifications.Dome.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.Brick
public import OAI.NumberTheory.Langlands.LatticeModifications.SingleTop
import OAI.NumberTheory.Langlands.AG.GD.Action.Shunt
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws

/-! # Rotation of the rank-one top class -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {u v : List (Step n E)} (σ : Equiv.Perm E)
  [ChowBM k] [Biv (Space k)] [Orientation k]

namespace chain

lemma brick_append :
    brick p k (u ++ v) =
      A.pull (left ..) (brick p k u) * A.pull (right ..) (brick p k v) := by
  induction u with
  | nil => rw [brick_nil,map_one,one_mul,right_nil]; exact (A.pull_id _).symm
  | cons s u ih =>
    conv =>
      lhs
      erw [brick_cons p k (u ++ v)]
      rw [ih, map_mul, ← A.pull_comp, ← A.pull_comp, right_right_cons, center_cons]
    conv =>
      rhs; lhs
      rw [brick_cons]
      erw [map_mul (A.pull (left p k (s::u) v)), ← A.pull_comp, ← A.pull_comp, left_left_cons]
    exact (mul_assoc ..).symm

end chain

namespace Rotary.Ratchet
open chain

omit [Orientation k] in
private lemma integral_scale {X Y : Space k} {f : Y ⟶ X} (α : Op f) (c : ℚ) (β : A Y) :
    (c • α).integral β = c • α.integral β := by
  rw [Op.integral_def, Op.integral_def, Op.smul_thenAs]
  exact map_smul (Op.postₗ ..) _ _

variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [ChernAPI k] [BrickMass p k n E] [SingleTop p k n E] (hp : Pace p k n E)
include hp

private lemma scaled_std {X : Space k} {i : X ⟶ chain p k v}
    (s : IsPullback i X.toPt (chain.src ..) (latSpace.stdHom ..))
    (d : ∀ s ∈ v, s.rank = 1) :
    A.pull i (A.pull (chain.F p k 1 σ v) (brick ..)) =
      A.pull i (((p : ℚ)^wordDim v) • brick p k v) := by
  let w := v.map (Step.map σ)
  have dw : ∀ s ∈ w, s.rank = 1 := by
    simpa [w] using d
  apply sub_eq_zero.mp
  rw [← map_sub]
  refine SingleTop.detect d s (Op.HasDegree.pull ?_ _) ?_
  · have g := (brick_degree p k w).pull (chain.F p k 1 σ v)
    rw [show wordDim w = _ from wordDim_map ..] at g
    exact Op.mem_graded.mp (Submodule.sub_mem _ (Op.mem_graded.mpr g)
      (Submodule.smul_mem _ _ (Op.mem_graded.mpr (brick_degree ..))))
  rw [← Op.pull_integral _ (chain.src_proper ..),map_sub,map_smul,brick_mass p k v d]
  let β := ((p : ℚ)^wordDim v) • chain.orient p k w
  have t := (hp σ v).pb
  have a : β.base t = chain.orient p k v := (hp σ v).act
  have g := β.pull_integral (chain.src_proper p k w) t (brick p k w)
  rw [integral_scale, brick_mass p k w dw,map_smul,map_one,a] at g
  exact (congrArg _ (sub_eq_zero.mpr g.symm)).trans (map_zero _)
variable [JetAcyclic p k n E] [Dome p k n E] {l m : ℕ}

private lemma scaled (r : Ratchet p k v l m)
    {X : Space k} (g : X ⟶ uAtlas p k σ u m) (y : X ⟶ chain p k v)
    (e : y ≫ chain.src .. = g ≫ returnLeg.base ..)
    (d : ∀ s ∈ v, s.rank = 1) :
    A.pull y (A.pull (chain.F p k 1 σ v) (brick ..)) =
      A.pull y (((p : ℚ)^wordDim v) • brick p k v) := by
  apply Dome.detect (by exact_mod_cast r.pos) g m
  intro R _ x j a b
  have s : (j ≫ isoJet.reverse ..) ≫ (isoJet.gd ..).src = (x ≫ y) ≫ chain.src .. := by
    change _ ≫ isoJet.src .. = _
    simp [e,b]
  let z := r.low.shunt _ _ s
  have ez : z ≫ chain.src .. = (Spec R).toPt ≫ latSpace.stdHom .. := by
    erw [show z = _ from rfl, r.low.shunt_over]
    change _ ≫ isoJet.tgt .. = _
    simp [a]
  have q := pb.isPullback (chain.src p k v) (latSpace.stdHom ..)
  have ac := (JetAcyclic.acyclic (p := p) (k := k) (n := n) (E := E) r.pos).src
  rw [← A.pull_comp, ← A.pull_comp x y, ← r.low.pull_shunt _ _ s ac,
    ← r.low.pull_shunt _ _ s ac (((p : ℚ)^wordDim v) • brick p k v)]
  unfold z at ez
  rw [← pb.lift_fst _ _ ez, A.pull_comp, scaled_std σ hp q d, ← A.pull_comp]

variable (u)

lemma rotate_brick (r : Ratchet p k v l m) (d : ∀ s ∈ v, s.rank = 1) :
    A.pull (uAtlas.rotate p k σ u v r.room)
      (A.pull (returnLeg.path ..) (brick ..)) =
    ((p : ℚ)^wordDim v) • A.pull (returnLeg.path ..) (brick ..) := by
  let g := uAtlas.rotate p k σ u v r.room
  let f := latSpace.F p k n 1 σ
  let d₀ := returnLeg.path (u++v) l f (𝟙 _)
  let j := returnLeg.clutch (u++v) l f (𝟙 _) ≫ isoJet.reverse ..
  have e : j ≫ (isoJet.gd ..).src = (d₀ ≫ right ..) ≫ chain.tgt .. :=
    Space.hom_ext fun _ x => uAtlas.backwards_src x
  let y := r.high.shunt _ _ e
  have b : g ≫ returnLeg.path .. ≫ chain.left .. = y ≫ chain.F p k 1 σ v :=
    Space.hom_ext fun _ x => uAtlas.rotate_left r.room x
  have a : g ≫ returnLeg.path .. ≫ chain.right .. = d₀ ≫ chain.left .. :=
    Space.hom_ext fun _ x => uAtlas.rotate_right r.room x
  have h := scaled σ hp r g y rfl d
  have hl : 0 < l := Nat.cast_pos.mp ((Nat.cast_pos.mpr r.pos).trans_le r.room.le)
  conv =>
    lhs
    rw [brick_append, map_mul,map_mul, ← A.pull_comp (returnLeg.path ..),
      ← A.pull_comp (returnLeg.path ..), ← A.pull_comp, ← A.pull_comp]
  unfold g at a b
  rw [a,b,A.pull_comp,h]
  unfold y
  erw [r.high.pull_shunt _ _ _ (JetAcyclic.acyclic hl).src, map_smul, smul_mul_assoc,
    brick_append,map_mul, ← A.pull_comp, ← A.pull_comp]
  congr 1
  exact mul_comm ..

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Ratchet
