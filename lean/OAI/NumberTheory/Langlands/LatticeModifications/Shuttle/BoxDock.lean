module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Flight
public import OAI.NumberTheory.Langlands.DG.SeqPost

/-!
# Explicit cells for sweeping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open DG.seq

lemma repack {C D : DGCat.{0}} (j : Strict C D) (hs : j.h.Full) (p : ℕ → C.Obj → Prop)
    (X : Diag seq D) (h : ∀ n : ℕ, ∃ y, p n y ∧ Nonempty (j.obj y ≅ X.ob n)) :
    ∃ Y : Diag seq C, (∀ n, p n (Y.ob n)) ∧ Nonempty ((j.post seq).obj Y ≅ X) := by
  choose y hy iso using h
  let e : ∀ n, j.h.obj (y n) ≅ X.ob n := fun n => (iso n).some
  choose f eq using fun n =>
    j.h.map_surjective ((e n).hom ≫ X.step n ≫ (e (n+1)).inv)
  refine ⟨seq.mk y f, hy, (seq.full_iso ((j.post seq).obj (seq.mk y f)) X e ?_).nonempty⟩
  intro n
  rw [Strict.post_step, seq.mk_step, eq]
  simp

lemma reorder {D : DGCat.{0}} (p : D.Obj → Prop) (X : Diag seq D)
    (h : ∀ n, ∃ y, Nonempty (X.ob n ≅ y) ∧ p y) :
    ∃ Y, Nonempty (X ≅ Y) ∧ ∀ n, p (Y.ob n) := by
  choose y iso hy using h
  let e := fun n => (iso n).some
  let f := fun n => (e n).inv ≫ X.step n ≫ (e (n+1)).hom
  exact ⟨seq.mk y f, (seq.full_iso _ (seq.mk y f) e (fun n => by
    rw [seq.mk_step]
    exact (Iso.hom_inv_id_assoc ..).symm)).nonempty, hy⟩

open Supply PIT
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M} {A : Face}
    {D : DGCat.{0}} [Stable D]

def Piled (w : Col → ℚ) (X : Diag seq (cpx (Raw H v))) : Prop :=
  ∀ n i, w ≤ ((X.ob n).cell i).grain.width

namespace Crate

variable (B : Crate A) (sub : A ⊆ H.st.F)

def Packed (X : Diag seq (cpx (Raw H v))) : Prop :=
  (∃ w, B.Core w ∧ Piled w X) ∧
    ∀ n i, B.cell H ((X.ob n).cell i).grain

def Gold (q : ℤ) (X : Diag seq (cpx (Raw H v))) : Prop :=
  B.Packed X ∧ ∀ n, Degrees q (X.ob n)

variable {P : Price D.triCat} {j : Enh (cpx (Raw H v)) D}

private lemma back (dc : P.DirectComplete)
    {X : Diag seq (cpx (Raw H v))} (h : B.Packed X) (x : P.Pres j X) :
    ∃ Y : (B.Bundle sub P j).Obj,
      Nonempty (((B.spill sub P j).obj Y).1 ≅ X) ∧
      ∀ q, B.Gold q X → B.Bright sub P j q Y := by
  let a := B.slope (v := v) sub
  obtain ⟨Y,e,⟨iso⟩⟩ := repack a (B.slope_qff sub).full
    (fun n y => a.obj y = X.ob n) X (fun n => by
      let z := X.ob n
      exact ⟨cpx.mk z.idx (fun i => ⟨_,h.2 n i⟩) z.shift z.d z.d_zero z.d_sq,
        rfl,⟨Iso.refl _⟩⟩)
  have y : P.Pres (B.restrict sub j) Y := by
    unfold Price.Pres
    rw [B.slope_comp]
    exact (Price.stable_strongSeq dc).via_iso ((j.post seq).h.mapIso iso.symm) x
  obtain ⟨w,hw,p⟩ := h.1
  have p' (n : ℕ) : ∀ i, w ≤ ((Y.ob n).cell i).grain.width := by
    have z := p n
    rw [← e] at z
    exact z
  refine ⟨⟨Y, ⟨w,hw, fun n => Built.cells (p' n)⟩, y⟩, ⟨iso⟩,
    fun q g => ⟨w,hw,fun n => ⟨?_,p' n⟩⟩⟩
  change Degrees q (a.obj (Y.ob n))
  rw [e]
  exact g.2 n

variable [Stable (B.Bundle sub P j)]

lemma dock (q : ℤ) (dc : P.DirectComplete) :
    Dock (B := (B.Bundle sub P j).triCat) (B.spill sub P j).h
      (B.Bright sub P j q) B.Packed (B.Gold q) where
  inwards Y := by
    obtain ⟨w,hw,h⟩ := Y.2.1
    obtain ⟨Z,⟨e⟩,p⟩ := reorder
      (fun (z : (cpx (B.cells H v)).Obj) => ∀ i, w ≤ (z.cell i).grain.width) Y.1 h
    let g := ((B.slope (v := v) sub).post seq).h
    exact ⟨g.obj Z, ⟨⟨w,hw,p⟩,fun n i => ((Z.ob n).cell i).grown⟩, ⟨g.mapIso e⟩⟩
  out h x := (B.back sub dc h x).imp fun _ k => k.1
  best h x := (B.back sub dc h.1 x).imp fun _ k => ⟨k.2 _ h,k.1⟩

end Crate

lemma sweeps {B : Crate A} (sub : A ⊆ H.st.F)
    {P : Price D.triCat} {j : Enh (cpx (Raw H v)) D}
    {θ : (Col → ℚ) → ℝ} (dc : P.DirectComplete)
    (h : ∀ w, B.Core w → ∀ (p : ℝ) (q : ℤ), -(q : ℝ)-1 < p - θ (-w) →
        ∀ X, P.Pres j X → Piled w X →
          Flight j P p B.Packed (B.Gold q) X) :
    Sweeps B sub P j θ := by
  intro _ _ c w hw p q pay W pile
  obtain ⟨X,⟨e⟩,k⟩ := reorder
    (fun (z : (cpx (Raw H v)).Obj) => ∀ i, w ≤ (z.cell i).grain.width) W.1 pile
  have x : P.Pres j X := (Price.stable_pres dc).via_iso e W.2
  have := (B.spill_qff sub P j).full
  exact (h w hw p q pay X x k).capture dc (B.dock sub q dc) c W e

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
