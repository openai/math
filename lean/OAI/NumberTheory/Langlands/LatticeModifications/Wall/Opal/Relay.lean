module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Gem

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Opal

open _root_.CategoryTheory AG Space Ordnance

variable {R : Roster} {S : Shape R} {A B C : Ordnance S}
    {O P Q : Layer S}

/-!
### Relaying fees

Model map with fee pull, also seen on the special fibers (Transplant).
See bare_fee for actual vertical pull.
-/

structure Relay (X : A.Cell O) (Y : B.Cell P) where
  m : Y.M.Map X.M
  fee : VDivR X.farm.param →ₗ[ℝ] VDivR Y.farm.param
  scalar : fee (VDivR.scalar _) = m.layer.e.val • VDivR.scalar _
  ok : (⟨fee, _, m.special.gdMap⟩ : X.farm.Transplant Y.farm).OK
  eval (V : ValEnv R.k) (y : Y.M.space V.R) (hy hx d) :
    VDivR.eval V y hy (fee d) = VDivR.eval V (m.map.app y) hx d

variable {X : A.Cell O} {Y : B.Cell P} {Z : C.Cell Q}

def Gem.relay {e} {Y : B.Cell O} (g : Gem e X Y) : Relay X Y :=
  ⟨g.m,g.fee,g.ram.symm ▸ g.scalar,g.ok,g.eval⟩

namespace Relay

def arrow (a : A.Body) {Y : A.Cell P} (f : X.Arrow Y) : Relay X Y :=
  ⟨f.map,f.transplant.fee,
    by rw [f.unit,f.scalar]; exact (one_smul ℕ _).symm,
    a.ok f,fun _ _ _ _ _ => VDivR.eval_pull ..⟩

variable (f : Relay X Y)

abbrev transplant : X.farm.Transplant Y.farm := ⟨f.fee,_,f.m.special.gdMap⟩

lemma param {D} (y : Y.M.space D) :
    X.farm.param.val (f.m.map.app y) = Y.farm.param.val y ^ f.m.layer.e.val := by
  change core.proj R.p _ (O.t.app ((f.m.map ≫ X.M.map).app y)) = _
  rw [f.m.over,Space.comp_app,f.m.layer.t]
  exact map_pow (core.proj R.p _).hom _ _

lemma away : Y.farm.param.Away X.farm.param f.m.map := by
  intro V y h
  erw [param]
  exact h.pow _

def trans (g : Relay Y Z) : Relay X Z where
  m := g.m.trans f.m
  fee := g.fee.comp f.fee
  scalar := by
    rw [LinearMap.comp_apply,f.scalar,map_nsmul,g.scalar,← mul_smul,mul_comm]
    rfl
  ok := by
    change (Farm.Transplant.mk _ _
      (g.m.special.trans f.m.special).gdMap : X.farm.Transplant Z.farm).OK
    rw [Special.Map.gd_trans]
    exact g.ok.comp f.ok
  eval V z hz hx d := by
    have hy := g.away.ne V hz
    exact (g.eval V z hz hy (f.fee d)).trans (f.eval V _ hy hx d)

lemma ext {f g : Relay X Y} (b : B.Body) (e : f.m = g.m) : f = g := by
  suffices f.fee = g.fee by cases f; cases g; cases e; cases this; rfl
  apply LinearMap.ext
  intro d
  obtain ⟨rows⟩ := (b.day Y).rows
  apply rows.ext (b.day Y).good
  intro j
  let s := rows.row j

  refine (f.eval s.A s.x s.hx (f.away.ne s.A s.hx) d).trans (Eq.trans ?_
    (g.eval s.A s.x s.hx (g.away.ne s.A s.hx) d).symm)
  simp only [e]

/-- Bare fees pull along the model map itself.
The surjectivity requested here is available in use. -/
lemma bare_fee (b : B.Body) (surj : Function.Surjective (VDivR.bare (t := Y.farm.param)))
    (d) : VDivR.bare (f.fee d) = VDivR.barePull f.away d := by
  -- As for Gem in Opal.Cut
  obtain ⟨w,hw⟩ := surj (VDivR.barePull f.away d)
  rw [← hw]
  refine congrArg _ ?_
  obtain ⟨rows⟩ := (b.day Y).rows
  apply rows.ext (b.day Y).good
  intro j
  let s := rows.row j
  have hy : Y.farm.param.bare.val s.x ≠ 0 := s.hx
  refine (f.eval s.A s.x s.hx (f.away.ne s.A s.hx) d).trans ?_
  calc
    _ = VDivR.eval s.A s.x hy (VDivR.barePull f.away d) :=
      (VDivR.eval_pull ..).symm
    _ = VDivR.eval s.A s.x hy (VDivR.bare w) := by rw [hw]
    _ = _ := VDivR.eval_pull ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Relay
