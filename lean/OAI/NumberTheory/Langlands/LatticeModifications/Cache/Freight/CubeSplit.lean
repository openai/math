module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlotMult
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeFire

/-! Fire iso for a cube or banner -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable (d : Bool) {i : I} {A B : Finset ℕ} {p s x : Batch M.N}

theorem cross_iso {q : Batch M.N}
    (solo : (M.R i).SoloSlot) (h : Disjoint A B)
    (hp : (p i).Stays A) (hq : (q i).Stays B) :
    (cross d p q i).IsIso := by
  cases d
  · exact (tBraid _ _).hom_isIso.seq (M.mult_isIso i solo h hp hq)
  · exact M.mult_isIso i solo h.symm hq hp

theorem cube_fire_iso {v : Grain M.N}
    (solo : (M.R i).SoloSlot) (h : Disjoint A B)
    (hp : (p i).Stays A) (hq : (stack s v.box x i).Stays B) :
    ((cube d p s v x).fire i).IsIso :=
  let a := (M.bench i).F
  (Mor.IsIso.of_seq_right ((congrArg Mor.IsIso (cube_fire d p i s v x)).mpr
    (a.map_isIso (cross_iso d solo h hp hq)))) (a.map_isIso (IsoA.hom_isIso _))


theorem banner_fire_iso {v : Batch M.N}
    (solo : (M.R i).SoloSlot) (h : Disjoint A B)
    (hp : (p i).Stays A) (hq : (stack s v x i).Stays B) :
    ((banner d p s v x).fire i).IsIso :=
  let a := (M.bench i).F
  (Mor.IsIso.of_seq_right ((congrArg Mor.IsIso (banner_fire d p i s v x)).mpr
    (a.map_isIso (cross_iso d solo h hp hq)))) (a.map_isIso (IsoA.hom_isIso _))

