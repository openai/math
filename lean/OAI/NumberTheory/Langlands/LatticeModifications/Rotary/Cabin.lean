module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Scaffold.Fork
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Crank
import OAI.NumberTheory.Langlands.SpacePullback

/-! Relative calibration over an endpoint of the rotary chain. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

variable {σ : E ≃ E} {w : List (Step n E)} {X : Space k}
variable [Finite E] {t l u : ℕ} {f : X ⟶ marked p k σ w} {M : Space k}

variable [BM (Space k)] [Biv (Space k)]

structure Cabin (S : Scaffold t l f u) (d : X ⟶ M)
    (o : Stroke (latSpace p k n E) M) (a : (isoJet.gd p k n E l).Action o.f) where
  strong : o.Strong
  endpt : d ≫ o.f = finish f
  post : S.Slope ⟶ a.gd.arr
  pin : S.Slope ⟶ a.gd.arr
  pjet : post ≫ a.map.arr = pb.snd .. ≫ clasp ..
  wire : pin ≫ a.map.arr = S.fork
  src : pin ≫ a.gd.src = S.label ≫ d
  tgt : pin ≫ a.gd.tgt = post ≫ a.gd.tgt

namespace Cabin

open Langlands

variable {S : Scaffold t l f u} {d : X ⟶ M} {o : Stroke (latSpace p k n E) M}
    {a : (isoJet.gd p k n E l).Action o.f} (c : Cabin S d o a)

def gate : hut l f ⟶ a.gd.arr :=
  a.targetSquare.lift (isoBundle.base .. ≫ prod.fst ≫ d) (isoBundle.jet ..)
    (by simp only [Category.assoc,c.endpt]; exact (isoBundle.jet_tgt ..).symm)

lemma gate_jet : c.gate ≫ a.map.arr = isoBundle.jet .. :=
  a.targetSquare.lift_snd ..

lemma gate_tgt : c.gate ≫ a.gd.tgt = isoBundle.base .. ≫ prod.fst ≫ d :=
  a.targetSquare.lift_fst ..

lemma triangle {A} (y : S.Slope A) :
    a.gd.Triangle ((S.front ≫ c.gate).app y) (c.pin.app y) (c.post.app y) := by
  refine ⟨?_,?_⟩
  · rw [← comp_app,← comp_app,c.src,Category.assoc,c.gate_tgt]
    rfl
  · refine a.targetSquare.app_ext ?_ ?_
    · change a.gd.tgt.app _ = _
      rw [GD.tgt_comp,← comp_app,c.tgt]; rfl
    · change a.map.arr.app _ = a.map.arr.app _
      simp only [GD.Map.comp,← Space.comp_app,c.pjet,c.wire,Category.assoc,c.gate_jet]
      exact (S.triangle y).comp

def step : hut l f ⟶ X ×ₛ M :=
  prod.lift (isoBundle.base .. ≫ prod.fst) (c.gate ≫ a.gd.src)

lemma step_o :
    c.step ≫ (o.east X).f = isoBundle.base .. := by
  refine prod.hom_ext rfl ?_
  have z : a.gd.src ≫ o.f = a.map.arr ≫ isoJet.src .. :=
    Space.hom_ext fun _ x => (a.map.src x).symm
  change c.gate ≫ a.gd.src ≫ o.f = _
  erw [z,← Category.assoc,c.gate_jet]
  exact isoBundle.jet_src ..

lemma step_front :
    S.front ≫ c.step = prod.lift S.label (c.post ≫ a.gd.src) := by
  refine prod.hom_ext rfl ?_
  refine Space.hom_ext fun _ y => ?_
  change a.gd.src.app ((S.front ≫ c.gate).app y) = a.gd.src.app (c.post.app y)
  rw [← (c.triangle y).comp, GD.src_comp]

variable [JetOrientation p k n E] [JetOrientationLaws p k n E]

lemma spliced :
    Splice (a.tooth o (spin p k n E l) rfl) (o.east X) S.W
      (prod.lift prod.snd (prod.fst ≫ d)) c.gate c.step := by
  refine splice (a.bite rfl c.strong) ((o.east_copy X).west (prod.fst ≫ d))
    S.copy_W (prod.hom_ext rfl c.gate_tgt) c.step_o ?_ c.gate_jet
  exact prod.hom_ext rfl (congrArg (prod.fst ≫ ·) c.endpt)

def ascent : Stroke (X ×ₛ M) (hut l f) :=
  Stroke.base _ c.spliced.pb

lemma lift_eq : o.east X ⨟ c.ascent = S.W := c.spliced.eq

end Cabin
end OAI.NumberTheory.Langlands.LatticeModifications.Rotary
