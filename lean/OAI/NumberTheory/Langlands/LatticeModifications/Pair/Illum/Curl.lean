module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate.Spin
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.MultNatural

/-!
# Whiskering tapes on slates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


variable [Serre.Available.{0}] (e : Echo U f.W)

open Bench.Thread

namespace Starlight

abbrev ribbon (f : Starlight) (U : UFrame I) (x y : f.Strand U) :=
  (f.see U).map ((f.via U).mul x y).hom

lemma ribbon_eq (x y : f.Strand U) :
    f.ribbon U x y =
      e.cue _ _ (fun i => f.W.F.map (f.tight.bind.t.mul (x.1 i) (y.1 i)).hom) := by
  exact e.map (f.via U x ⊗ₒ f.via U y) (f.via U (x ⊗ₒ y))
    (fun i => (f.tight.bind.t.mul (x.1 i) (y.1 i)).hom)

variable {x y z : f.Strand U}

lemma hum_cue (g : Arr x y) :
    f.hum U g = e.cue (f.via U x) (f.via U y) g := rfl

lemma ribbon_wl (g : Arr x y) (z) :
    e.A.wl (f.via U z) (f.hum U g) ≫ₐ f.ribbon U z y =
      f.ribbon U z x ≫ₐ
      f.hum U (x:=z ⊗ₒ x) (y:=z ⊗ₒ y) (fun i => f.B.A.wl (z.1 i) (g i)) := by
  erw [ribbon_eq e, ribbon_eq e, hum_cue e, hum_cue e, e.wl, e.seq,e.seq]
  congr 1
  funext i
  have k := f.W.pull_wl f.tight.bind.t (X := x.1 i) (X':=y.1 i) (g i) (z.1 i)
  exact k


lemma ribbon_wr (g : Arr x y) (z) :
    e.A.wr (f.hum U g) (f.via U z) ≫ₐ f.ribbon U y z =
      f.ribbon U x z ≫ₐ
      f.hum U (x:=x ⊗ₒ z) (y:=y ⊗ₒ z) (fun i => f.B.A.wr (g i) (z.1 i)) := by
  have h :
      e.A.wr (f.hum U g) (f.via U z) =
        e.cue _ _ (fun i => f.W.A.wr (g i) (f.tight.bind.t (z.1 i))) :=
    e.step.wr_map (f.via U x) (f.via U y) (f.via U z) g
  erw [ribbon_eq e, ribbon_eq e,h,hum_cue e, e.seq,e.seq]
  congr 1
  funext i
  have k := f.W.pull_wr f.tight.bind.t (X := x.1 i) (X':=y.1 i) (g i) (z.1 i)
  exact k

lemma hum_square {w : f.Strand U} (a : Arr x y) (b : Arr y z)
    (c : Arr x w) (d : Arr w z) (h : ∀ i, a i ≫ₐ b i = c i ≫ₐ d i) :
    f.hum U a ≫ₐ f.hum U b = f.hum U c ≫ₐ f.hum U d := by
  have h' := (f.setting U).same (x:=x) (y:=z)
    (f:=fun i => a i ≫ₐ b i) (g:=fun i => c i ≫ₐ d i) (.of_forall h)
  exact ((f.setting U).seq a b).symm.trans (h'.trans ((f.setting U).seq c d))

end Starlight

namespace Slate

variable {s t u : Slate f U m}

lemma Poses.ribbon (p : s.Poses t) :
    (f.see U).map p.band = f.ribbon U s.tray t.tray ≫ₐ f.hum U (wire p.weave) := by
  rw [band, AF.map_seq, f.hum_pas]

lemma band_wr (g : Tape (f.press m) s.box t.box) (p : s.Poses u) (q : t.Poses u) :
    e.A.wr (s.voice t g) u.full ≫ₐ (f.see U).map q.band =
      (f.see U).map p.band ≫ₐ p.slate.voice q.slate (g.wr u.box) := by
  rw [p.ribbon, q.ribbon, voice, voice, ← Mor.seq_assoc,
      Starlight.ribbon_wr e, Mor.seq_assoc, Mor.seq_assoc]
  congr 1
  exact Starlight.hum_square _ _ _ _
    (fun i => (f.press m).mult_wr i (g.val i) (u.box i))

lemma band_wl (g : Tape (f.press m) s.box t.box) (p : u.Poses s) (q : u.Poses t) :
    e.A.wl u.full (s.voice t g) ≫ₐ (f.see U).map q.band =
      (f.see U).map p.band ≫ₐ p.slate.voice q.slate (g.wl u.box) := by
  rw [p.ribbon, q.ribbon, voice, voice, ← Mor.seq_assoc,
      Starlight.ribbon_wl e, Mor.seq_assoc, Mor.seq_assoc]
  congr 1
  exact Starlight.hum_square _ _ _ _
    (fun i => (f.press m).mult_wl i (u.box i) (g.val i))

lemma fuse_wr (g : Tape (f.press m) s.box t.box) (p : s.Poses u) (q : t.Poses u) :
    e.A.wr (s.voice t g) u.full ≫ₐ t.fuse u =
      s.fuse u ≫ₐ mealMap U (f.lamp m) (g.wr u.box) := by
  rw [p.fuse, q.fuse, ← Mor.seq_assoc, band_wr e g p q,
      Mor.seq_assoc, Mor.seq_assoc, p.slate.solo_meal q.slate (g.wr u.box)]

lemma fuse_wl (g : Tape (f.press m) s.box t.box) (p : u.Poses s) (q : u.Poses t) :
    e.A.wl u.full (s.voice t g) ≫ₐ u.fuse t =
      u.fuse s ≫ₐ mealMap U (f.lamp m) (g.wl u.box) := by
  rw [p.fuse, q.fuse, ← Mor.seq_assoc, band_wl e g p q,
      Mor.seq_assoc, Mor.seq_assoc, p.slate.solo_meal q.slate (g.wl u.box)]

end Slate

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
