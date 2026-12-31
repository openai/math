module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelExtra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.RackMerge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.ShadeReservoir
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Packing at levels

The neutral bin from arithmetic returns gives a rack after passage to
generic arrows (strict tensor). As the nWeak images are clear for any
level, racks are level-independent at heart. Here we check the needed
supply separately at each level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open scoped Ac
open ArithmeticIntersections Arith Cardinal

namespace Tooth

open CategoryTheory.Langlands

variable {R : Arith} [R.NeutralTensor] {Z X T : R.N}

@[expose] def weaken (t : Tooth Z X) : Tooth (R.nWeak Z) (R.nWeak X) :=
  ⟨R.nWeak t.Y, R.nWeak.iso t.e⟩

private theorem wr {X Y : R.N} (f : Mor X Y) (Z) :
    R.nWeak.map (f ▷ₐ Z) = R.nWeak.map f ▷ₐ (R.nWeak Z) := by
  have h : R.nWeak.map (f ▷ₐ Z) = R.nWeak.map f ⊗ₐ R.nWeak.map (aid Z) :=
    Bundle.map_tensor (R.ofN X) (R.ofN Z) (R.ofN Y) (R.ofN Z) ..
  simpa only [AF.map_aid] using h

private theorem assoc (X Y Z : R.N) :
    R.nWeak.map (tAssoc X Y Z).hom = (tAssoc (R.nWeak X) (R.nWeak Y) (R.nWeak Z)).hom :=
  Bundle.map_tAssoc_hom (R.ofN X) (R.ofN Y) (R.ofN Z)

private theorem braid (X Y : R.N) :
    R.nWeak.map (tBraid X Y).hom = (tBraid (R.nWeak X) (R.nWeak Y)).hom :=
  Bundle.map_tBraid_hom (R.ofN X) (R.ofN Y)

private theorem swap (X Y Z : R.N) :
    R.nWeak.map (tSwapRight X Y Z).hom =
      (tSwapRight (R.nWeak X) (R.nWeak Y) (R.nWeak Z)).hom := by
  rw [tSwapRight_hom, AF.map_seq, AF.map_seq, wr, assoc, braid, braid]
  rfl

omit [R.NeutralTensor] in
private theorem also_inv {X Y : R.N} {i : IsoA X Y} {j : IsoA (R.nWeak X) (R.nWeak Y)}
    (h : R.nWeak.map i.hom = j.hom) : R.nWeak.map i.inv = j.inv := by
  have e : R.nWeak.iso i = j := IsoA.ext h
  exact congrArg IsoA.inv e

theorem weaken_flip (t : Tooth Z X) :
    R.nWeak.map t.flip = t.weaken.flip := by
  rw [flip, AF.map_seq, AF.map_seq, swap, wr, wr]
  rfl

theorem Fuse.weaken {t : Tooth Z X} {u : Tooth Z T} {v : Tooth Z (X ⊗ₒ T)}
    (h : t.Fuse u v) : t.weaken.Fuse u.weaken v.weaken := by
  have e := congrArg R.nWeak.map h
  simp only [AF.map_seq] at e
  rw [assoc, also_inv (assoc ..), swap, also_inv (swap ..), wr, wr, weaken_flip,
    weaken_flip,weaken_flip] at e
  exact e

end Tooth

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores]
  [AllLengths B.R.N]

omit [L.CoreScores] [AllLengths B.R.N] in
theorem size_n (X : B.R.N) :
    L.wires.size (B.R.nWeak X) = len B.R.N X :=
  L.wires_size X

theorem Reservoir.rack (hr : Reservoir B.R) {P : Pool L.wires.Live}
    (I : Set P.I) (hi : #I ≤ 𝔠) :
    ∃ z : L.wires.Live, L.wires.size z.val = 1 ∧ Nonempty (Rack I z) := by
  let f : L.wires.Live → B.R.N := Subtype.val
  have pos (x : L.wires.Live) : 0 < len B.R.N (f x) :=
    (size_n L _).symm ▸ x.property
  have supply (r : ℝ) (h : 0 < r) : ∃ x, len B.R.N (f x) = r := by
    obtain ⟨X,hX⟩ := AllLengths.exists_len (C := B.R.N) r h.le
    exact ⟨⟨B.R.nWeak X, by rw [size_n,hX]; exact h⟩, hX⟩
  obtain ⟨b⟩ := hr.bin pos supply I hi
  have hz := (size_n L b.Z).trans b.size
  refine ⟨⟨_,hz.symm ▸ one_pos⟩, hz, ⟨⟨fun x a => (b.tooth x a).weaken,
    fun x y d a c => (b.fuse x y d a c).weaken, fun x a =>
      L.clear_nWeak (b.tooth x a).e.hom⟩⟩⟩

theorem Reservoir.supply (hr : Reservoir B.R) (I : Set B.pool.I) (hi : #I ≤ 𝔠) :
    ∃ z : L.wires.Live, Nonempty (Rack (W := L.wires) (P := B.pool) I z) :=
  let ⟨_,_,h⟩ := hr.rack L (P := B.pool) I hi
  ⟨_,h⟩

theorem Reservoir.pack (hr : Reservoir B.R)
    {ι : Type} (X : ι → L.wires.C) (small : #ι ≤ 𝔠) (pos : ∀ i, 0 < L.wires.size (X i)) :
    ∃ Z, L.wires.size Z = 1 ∧ ∀ i, ∃ Y, 0 < L.wires.size Y ∧
      ∃ e : IsoA (X i ⊗ₒ Y) Z, L.wires.score.Clear e.hom := by
  let P : Pool L.wires.Live := B.pool
  let x (i : ι) : L.wires.Live := ⟨X i,pos i⟩
  choose r hr' using (fun i => P.fresh_finset ∅ (x i))
  obtain ⟨z,hz,⟨k⟩⟩ := hr.rack L (P := P) (Set.range r) (mk_range_le.trans small)
  refine ⟨_,hz,fun i => ?_⟩
  let u := P.single (x i) (r i) (hr' i).1
  have a : Fits (Set.range r) u := by simp [Fits,u]
  let t := k.tooth u a
  exact ⟨_,t.positive z.property, (tBraid _ _).trans t.e,
    (L.wires.clear_tBraid ..).seq (k.clear u a)⟩
