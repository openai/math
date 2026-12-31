module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure

/-!
# Luminosity of a battery cube
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Bench.Thread

set_option autoImplicit false

variable [Serre.Available.{0}]

namespace Slate

variable {b s t z : Slate f U m} {v : f.Strand U}

/-- The annual cube equation. -/
def Fires (a : Mor v b.tray) (T : Tape (f.press m) b.box z.box)
    (q : Mor v z.tray) :=
  ∀ i, wire a i ≫ₐ (f.press m).fire i (T.val i) = wire q i

lemma Fires.solo {a : Mor v b.tray} {T} {q}
    (h : Fires (z := z) a T q) :
    (f.see U).map ((f.via U).map a) ≫ₐ b.solo.hom ≫ₐ mealMap U (f.lamp m) T =
      (f.see U).map ((f.via U).map q) ≫ₐ z.solo.hom := by
  rw [f.hum_pas, f.hum_pas, solo_meal, ← Mor.seq_assoc]
  congr 1
  exact ((f.setting U).seq _ _).symm.trans ((f.setting U).same (.of_forall h))

variable {a : Mor (s.tray ⊗ₒ t.tray) b.tray}

abbrev roll (a : Mor (s.tray ⊗ₒ t.tray) b.tray) :=
  ((f.via U).mul _ _).hom ≫ₐ (f.via U).map a

lemma Fires.north (p : s.Poses t) {T}
    (h : Fires (z := p.slate) a T p.weave) :
    (f.see U).map (roll a) ≫ₐ b.solo.hom ≫ₐ mealMap U (f.lamp m) T = s.fuse t := by
  rw [roll, AF.map_seq, Mor.seq_assoc, h.solo, p.fuse, Poses.band, AF.map_seq, Mor.seq_assoc]

lemma Fires.south (p : t.Poses s) {T}
    (h : Fires (z := p.slate) a T ((tBraid _ _).hom ≫ₐ p.weave)) :
    (f.see U).map (roll a) ≫ₐ b.solo.hom ≫ₐ mealMap U (f.lamp m) T =
      (f.see U).map (tBraid _ _).hom ≫ₐ t.fuse s := by
  rw [roll, AF.map_seq, Mor.seq_assoc, h.solo, p.fuse, Poses.band,
    ← Mor.seq_assoc, ← AF.map_seq, AF.map_seq (f.via U).toAF,
    ← Mor.seq_assoc, (f.via U).braid, Mor.seq_assoc,
    AF.map_seq, Mor.seq_assoc]

end Slate
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
