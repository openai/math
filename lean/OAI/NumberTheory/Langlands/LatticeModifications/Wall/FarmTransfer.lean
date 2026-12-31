module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Transplant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmMap
public import OAI.NumberTheory.Langlands.AG.Dense
import OAI.NumberTheory.Langlands.AG.Sturdy

/-!
# Farm maps and their transplants
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space

section
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f g : X ⟶ Y}

private lemma arr_ext {a b : GD.Map G H f} (e : a.arr = b.arr) : a = b := by
  cases a; cases b; cases e; rfl

lemma pull_eq_of_arr {a : GD.Map G H f} {b : GD.Map G H g}
    (e : f = g) (h : a.arr = b.arr) : EPicR.pull a = EPicR.pull b := by
  subst e; rw [arr_ext h]

end

variable {R : Roster} {S : Shape R} {O P T : Layer S}

namespace Reframe.Equivariant

open Shape

variable {X Y Z : Space R.k} {l m n : ℕ∞}
  {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs} {s : Z ⟶ S.inputs}
  {A : Reframe l q} {B : Reframe m r} {C : Reframe n s}

lemma gd_refl (h : A.Equivariant A (𝟙 X)) : h.map = GD.refl A.gd :=
  arr_ext (by ext _ x : 2; exact Arrow.ext rfl (Actor.lower_refl x.actor))


lemma gd_trans {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : A.Equivariant B f) (b : B.Equivariant C g) :
    (a.trans b).map = a.map.trans b.map :=
  arr_ext (by ext _ x : 2; exact Arrow.ext rfl (Actor.lower_lower ..).symm)

lemma gd_congr {f g : X ⟶ Y}
    (a : A.Equivariant B f) (b : A.Equivariant B g) (h : f = g) :
    a.map.arr = b.map.arr := by subst h; rfl

end Reframe.Equivariant

namespace Special.Map

variable {f : O.Map P} {g : P.Map T} {X : Special O} {Y : Special P} {Z : Special T}

lemma gd_refl : (refl X).gdMap = GD.refl X.gd := (refl X).equivariant.gd_refl

lemma gd_trans (a : Map f X Y) (b : Map g Y Z) :
    (a.trans b).gdMap = a.gdMap.trans b.gdMap := a.equivariant.gd_trans b.equivariant

end Special.Map

namespace Farm.Map

variable {M : Farm O} {N : Farm P} {Q : Farm T}

def refl (M : Farm O) : M.Map M where
  layer := .refl _
  map := 𝟙 _
  t _ := (R.ram_one _).symm
  gdMap := GD.refl _
  special := .refl _
  comm := rfl
  comm_arr := by rw [Special.Map.gd_refl]; rfl


def trans (a : M.Map N) (b : N.Map Q) : M.Map Q where
  layer := a.layer.trans b.layer
  map := a.map ≫ b.map
  t _ := by rw [comp_app,b.t,a.t]; exact (R.ram_mul ..).symm
  gdMap := a.gdMap.trans b.gdMap
  special := a.special.trans b.special
  comm := by
    change (a.special.map ≫ b.special.map) ≫ _ = _
    rw [Category.assoc,b.comm,← Category.assoc,a.comm,Category.assoc]
  comm_arr := by
    rw [Special.Map.gd_trans]
    change (a.special.gdMap.arr ≫ b.special.gdMap.arr) ≫ _ = _
    rw [Category.assoc,b.comm_arr,← Category.assoc,a.comm_arr, Category.assoc]
    rfl

variable (a : M.Map N)

lemma param_eq ⦃A⦄ (x : M.space A) :
    N.param.val (a.map.app x) = M.param.val x ^ (a.layer.e : ℕ) := by
  change core.proj R.p _ (N.t.app _) = _
  rw [a.t]
  exact map_pow (core.proj R.p _).hom _ _

lemma away : M.param.Away N.param a.map :=
  fun _ _ h => by rw [a.param_eq]; exact h.pow _

def transplant : N.Transplant M where
  fee := VDivR.pull a.gdMap a.away
  sp := a.special.map
  map := a.special.gdMap

lemma fee_scalar :
    a.transplant.fee (VDivR.scalar _) = (a.layer.e : ℕ) • VDivR.scalar _ :=
  VDivR.pull_scalar _ _ _ a.param_eq


lemma ok (m : M.param.Regular) (n : N.param.Regular) : a.transplant.OK where
  rational h := h.map _
  eff h := h.pull _ _
  scalar := ⟨(a.layer.e : ℕ), Nat.cast_pos.mpr a.layer.e.pos, by
    rw [Nat.cast_smul_eq_nsmul,a.fee_scalar]⟩
  supp {d} h := by
    ext x
    change ptMap M.spIncl x ∈ VDivR.supp (VDivR.pull _ _ d) ↔
      ptMap N.spIncl (ptMap a.special.map x) ∈ VDivR.supp d
    rw [h.supp_pull n m, Set.mem_preimage, ← ptMap_comp, ← ptMap_comp, a.comm]
  cl d := by
    change EPicR.pull _ (VDivR.cls (VDivR.pull _ _ d)) =
      EPicR.pull a.special.gdMap (EPicR.pull _ _)
    rw [VDivR.cls_pull, ← EPicR.pull_comp, ← EPicR.pull_comp]
    exact DFunLike.congr_fun (pull_eq_of_arr a.comm.symm a.comm_arr.symm) _

lemma transplant_refl : (refl M).transplant = .id _ :=
  Transplant.ext (LinearMap.ext fun _ => VDivR.pull_id _ _) rfl (heq_of_eq Special.Map.gd_refl)

lemma transplant_trans (b : N.Map Q) :
    (a.trans b).transplant = a.transplant.comp b.transplant :=
  Transplant.ext (LinearMap.ext fun _ => VDivR.pull_comp _ a.away _ b.away _)
    rfl (heq_of_eq (a.special.gd_trans b.special))

end Farm.Map
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
