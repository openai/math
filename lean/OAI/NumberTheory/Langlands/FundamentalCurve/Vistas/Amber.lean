module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Packet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Conduit
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.ConduitTrace

/-!
# Through amber
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram Spec
open scoped Ac

variable {A : Type} {d : ℕ} [NeZero d] {D : Data A}

namespace Cube

variable {C E : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
  (F : Conduit (WireSys.ofCategory C) (WireSys.ofCategory E))
  {B : C} {B' : E} (p : F.plan B B')

def send (g : Cube d D B) : Cube d D B' where
  one := F.send p g.one
  two := F.send (F.pair p p) g.two
  three := F.send (F.pair p (F.pair p p)) g.three
  four := F.send (F.pair (F.pair p p) (F.pair p p)) g.four

theorem Valid.send {g : Cube d D B} (h : g.Valid) :
    (g.send F p).Valid where
  one := (F.send_law ..).trans h.one
  two := (F.send_law ..).trans h.two
  three := (F.send_law ..).trans h.three
  four := (F.send_law ..).trans h.four

  l := by dsimp [Cube.send]; rw [← F.send_cyl p p]; exact h.l.push _
  r := by dsimp [Cube.send]; rw [← F.send_lcyl p]; exact h.r.push _
  tl := by dsimp [Cube.send]; rw [← F.send_cyl p (F.pair p p)]; exact h.tl.push _
  t12 := by dsimp [Cube.send]; rw [← F.send_cyl12 p p p]; exact h.t12.push _
  t23 := by dsimp [Cube.send]; rw [← F.send_lcyl p]; exact h.t23.push _
  t13 := by dsimp [Cube.send]; rw [← F.send_cyl13 p p p]; exact h.t13.push _
  fl := by dsimp [Cube.send]; rw [← F.send_cyl (F.pair p p) (F.pair p p)]; exact h.fl.push _
  fr := by dsimp [Cube.send]; rw [← F.send_lcyl (F.pair p p)]; exact h.fr.push _
  f24 := by dsimp [Cube.send]; rw [← F.send_edge24 p p p]; exact h.f24.push _

end Cube

open ArithmeticIntersections Spindle

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
  {B C : Spindle.Clear U R} {Y : Type} [MeasurableSpace Y]

section

-- plan calculations
private abbrev amberF (U : UFrame I) (R : Arith) [R.NeutralTensor] :=
  (amberTrace U R).conduit

private abbrev here (B : Spindle.Clear U R) : (amberF U R).plan B (amber U R B) :=
  IsoA.refl _

private theorem pair_here (B C : Spindle.Clear U R) :
    (amberF U R).pair (here B) (here C) = here (B ⊗ₒ C) := by
  change ((amber U R).mul _ _).symm.trans ((IsoA.refl _).tensor (.refl _)) = IsoA.refl _
  rw [amber_mul]
  let X := amber U R B
  let Y := amber U R C
  apply IsoA.ext
  change aid _ ≫ₐ aid X ⊗ₐ aid Y = aid (X ⊗ₒ Y)
  simp

private theorem send_here (m : Tape B Y) :
    (amberF U R).send (here B) m = m.push (amberCut _) := by
  apply Meter.ext
  intro e he
  change (aid (amber U R B)).push (amberCut _ (m.cell e)) = amberCut _ (m.cell e)
  simp

theorem Cube.Valid.raw {g : Cube d D B} (h : g.Valid) : g.raw.Valid := by
  have he : g.send (amberF U R) (here B) = g.raw := by
    unfold Cube.send Cube.raw
    rw [pair_here, pair_here, pair_here, send_here, send_here, send_here, send_here]
  rw [← he]
  exact h.send ..

end

theorem On.amber_map {i : Mor C B} {m : Tape B Y} {e} (h : On i m e) :
    On ((amber U R).map i) (m.push (amberCut _)) e where
  monic := (amber_exact U R).map_monic h.monic
  meas := h.meas
  range := by
    change _ = (amber U R).toAF.sub (m.cell e)
    rw [← h.range, (amber_exact U R).sub_range]


theorem On.amber_clear {m : Tape B Y} {e} {j : Mor (amber U R C) (amber U R B)}
    (h : On j (m.push (amberCut _)) e)
    {i : Mor C B} (eq : (amber U R).map i = j) :
    Gauge.Cells {x | ClearCut (X := C) x} h.sub := by
  subst j
  exact fun s => ⟨i.pull (m.cell s), (amber_exact U R).sub_pull ..⟩

theorem amber_map_tensor {B' C' : Spindle.Clear U R} (i : Mor C B) (j : Mor C' B') :
    (amber U R).map (i ⊗ₐ j) = (amber U R).map i ⊗ₐ (amber U R).map j := by
  have h := (amber U R).mul_nat i j
  rw [amber_mul, amber_mul] at h
  simpa using h.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas
