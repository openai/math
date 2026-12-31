module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Touchstone

/-! # Next letter of the current tour -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}

namespace Alto
variable (c : Alto B i)

lemma over : Over c.b s := GD.Pixel.le_iff.mp (H.sub _) c.front

lemma generic :
    c.a.point (c.g ≫ c.K.regGen c.L) = Y.spIncl.app c.b.gen.pt := by
  change Y.space.map _ _ = Y.spIncl.app (Y.special.space.map _ _)
  rw [Y.space.map_comp,Y.spIncl.naturality,←c.renders]
  rfl

abbrev foot := c.g (c.a.wire.val i)

variable (v : Atrium H)
include v

lemma foot_nz : c.foot ≠ 0 := fun e => c.edge <|
  (c.a.wire.vanish v.cuts c.generic c.front).mpr
    (show (c.K.regGen _) c.foot = _ by rw [e,map_zero])

lemma front_zero {j : Fin d} (l : j < i) :
    c.g (c.a.wire.val j) = 0 :=
  Subtype.ext ((c.a.wire.cut v.cuts c.generic c.over i.isLt.le).mp c.front j l)

lemma clock_zero : c.g c.a.clock = 0 := by
  refine Subtype.ext ((c.a.dry v.toFirm (primeMap (c.g ≫ c.K.regGen _) ⊥)).mp
    ⟨point c.b.gen.pt ⊥,?_⟩)
  rw [ptMap_point,←c.generic]
  exact point_map ..

end Alto

namespace Touch
variable {c : Alto B i} {δ : ℝ} (x : Touch ct c δ)

abbrev val (a : c.a.A) : F.K := (x.lift a : unitBall F.K).1

abbrev locval (a : c.K.Reg c.L) : F.K := (x.loc a : unitBall F.K).1

def chord (j : Fin d) := x.val (c.a.wire.val j) / x.locval c.foot

def Head : Prop := x.locval c.foot ≠ 0 ∧ c.a.sight x.lift i = ‖x.locval c.foot‖

lemma Crown.eventually_head (v : Atrium H) {l : Filter (Touch ct c δ)} (h : Crown l) :
    ∀ᶠ x in l, x.Head := by
  obtain ⟨r,p,g⟩ := h.near (c.a.wire.val i)
  filter_upwards [g,(h.full _ (c.foot_nz v)).eventually (lt_mem_nhds p)] with x g m
  have e : ‖x.val (c.a.wire.val i) - x.locval c.foot‖ < ‖x.locval c.foot‖ := g.trans_lt m
  refine ⟨norm_pos_iff.mp ((norm_nonneg _).trans_lt e),?_⟩
  have z := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm e.ne
  rw [sub_add_cancel,max_eq_right e.le] at z
  exact z

lemma chord_le {t k} (s : x.Seed W ℓ u t k) (h : x.Head) {j} (l : j < i) :
    ‖x.chord j‖ ≤ Real.exp (-t j) := by
  rw [chord,norm_div,div_le_iff₀ (norm_pos_iff.mpr h.1),← h.2]
  exact s.2.2 j l

end Touch
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
