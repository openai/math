module

public import OAI.NumberTheory.Langlands.SceneGenerate
public import OAI.NumberTheory.Langlands.Bounds
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-! # Density of finite circuits and extension of bounded charges -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Filter

variable {ι : Type} {L : Lab ι} {A : Scene L}
  {m n : Seal.Mode} {z : ι → ℂ}

/-- All prices comparable. -/
def Joined (A : Scene L) (n : Seal.Mode) : Prop :=
  ∀ ⦃z y⦄, z ∈ L.tube → y ∈ L.tube →
    ∃ d, ((A.sec n).P.price z).Close ((A.sec n).P.price y) d

variable [SealLaw]

theorem Joined.mono (j : A.Joined n) (h : A.Ready) (le : m ≤ n) :
    A.Joined m := by
  intro z y hz hy
  obtain ⟨_,b⟩ := j hz hy
  exact ⟨_,((h.grow le).shows hz).close ((h.grow le).shows hy) b⟩

theorem Ready.regular (h : A.Ready) (m) (hz : z ∈ L.tube) :
    ((A.sec m).P.price z).Regular :=
  (h.display m hz).regular (h hz).regular

namespace Density

/-- Lifting through the diagonal square. -/
theorem lift [BUP.Law] (h : A.Ready) (le : m ≤ n)
    {I : Type} {U : UFrame I} [U.CI]
    {K : BUP U (fun _ => (A.sec m).C)} {H : BUP U (fun _ => (A.sec n).C)}
    (k : ∀ ⦃z⦄, z ∈ L.tube → K.Mirror ((A.sec m).P.price z))
    (l : ∀ ⦃z⦄, z ∈ L.tube → H.Mirror ((A.sec n).P.price z)) :

    ∃ R : (A.sec n).C ⟶ K.cat,
      A.grow m n ≫ R = K.diagonal ∧
      R ≫ K.send H id (fun _ => A.grow m n) = H.diagonal ∧
      ∀ ⦃z⦄ (hz : z ∈ L.tube), R.Shows ((A.sec n).P.price z) (k hz).fare 1 := by
  obtain ⟨_,hz⟩ := tube_nonempty L
  let p z := K.nowPrice (fun _ => (A.sec m).P.price z) (k hz).priced
  let q z := H.nowPrice (fun _ => (A.sec n).P.price z) (l hz).priced
  let d := K.send H id (fun _ => A.grow m n)
  have hd : ∀ ⦃z⦄, z ∈ L.tube → d.Shows (p z) (q z) 1 :=
    fun _ a => (k a).send_shows (l a) tendsto_id
      (Eventually.of_forall fun _ => (h.grow le).shows a)
  let g := (A.gen m).post K.diagonal.h
  let i : (A.gen n).post H.diagonal.h ≅ g.post d.h :=
    let j : K.diagonal ≫ d = _ := (k hz).square (l hz) ((h.grow le).shows hz)
    Graph.Rep.isoPost (h.grow le).gen.some.symm _ ≪≫
    (A.gen m).postIso ((DMap.hComp _ _).symm ≪≫
      eqToIso (congrArg DMap.h j.symm) ≪≫ DMap.hComp _ _)
  have a : A.At n q (g.post d.h) (1*1) H.diagonal := by
    rw [one_mul]
    exact ⟨⟨i⟩,fun _ b => (l b).diagonal_shows (h.regular _ b)⟩
  have hp : ∀ m, ∀ ⦃z⦄, z ∈ L.tube → Seal.Mode.Complete m (p z) :=
    fun m _ b => m.complete (k b).complete
  obtain ⟨t,e⟩ := h.lift (hp n) (fun _ b => n.complete (l b).complete) hd a
  refine ⟨_,?_,e,t.shows⟩
  have b : A.At m p g 1 K.diagonal :=
    ⟨⟨Iso.refl _⟩,fun _ b => (k b).diagonal_shows (h.regular _ b)⟩
  exact h.unique (hp m) (h.restrict le t) b

variable (A m z)

def pane : BUP UFrame.omega (fun _ => (A.sec m).C) :=
  BUP.now _ _ (fun _ => (A.sec m).P.price z)

variable {A m z}

omit [SealLaw] in
theorem mirror (j : A.Joined m) (hz : z ∈ L.tube) :
    ∀ ⦃y⦄, y ∈ L.tube → (pane A m z).Mirror ((A.sec m).P.price y) := by
  intro y hy
  obtain ⟨_,d⟩ := j hz hy
  exact (BUP.matches_now _ _ _).close (Eventually.of_forall fun _ => d)

end Density


namespace Ready
open Density

variable [BUP.Law] (h : A.Ready) (j : A.Joined n) (hz : z ∈ L.tube)
include h j hz

/-- Cone-cost density of the image of any smaller sealing.
In particular this applies to the finite sealing. -/
theorem density (le : m ≤ n) :
    ((A.sec n).P.price z).Pervades (Set.range (A.grow m n).obj) := by
  obtain ⟨R,_,e,_⟩ := Density.lift h le (mirror (j.mono h le) hz) (mirror j hz)
  exact (mirror (j.mono h le) hz hz).pervades (mirror j hz hz) ((h.grow le).shows hz) R e

theorem pervades {U : (A.sec n).C.Obj → Prop}
    (st : (A.sec n).C.triCat.Stable U)
    (seed : ∀ i, U ((A.gen n).obj i))
    (cl : ∀ z, z ∈ L.tube → ((A.sec n).P.price z).CutClosed U) :
    ((A.sec n).P.price z).Pervades U := by
  apply (h.density j hz n.finite_le).mono
  rintro _ ⟨x,rfl⟩
  exact h.finite (h.grow n.finite_le) st seed cl x

variable {E : Type*} [NormedAddCommGroup E] {a b : ℝ}

/-- P4 solves:bounded and determination part P5 detec:dense. -/
theorem charge_ext (le : m ≤ n) {v w : (A.sec n).C.triCat → E}
    (hv : IsCharge v) (hw : IsCharge w)
    (bv : ∀ x, ‖v x‖ ≤ a * ((A.sec n).P.price z).mass x)
    (bw : ∀ x, ‖w x‖ ≤ b * ((A.sec n).P.price z).mass x)
    (e : ∀ x, v ((A.grow m n).obj x) = w ((A.grow m n).obj x)) :
    v = w := by
  apply (h.density j hz le).ext (hv.lipCost bv) (hw.lipCost bw)
  rintro _ ⟨x,rfl⟩
  exact e x

/-- Extension part P5 detec:dense. -/
theorem extend_charge [ProperSpace E] (le : m ≤ n) {w : (A.sec m).C.triCat → E}
    (hw : IsCharge w) (bw : ∀ x, ‖w x‖ ≤ b * ((A.sec m).P.price z).mass x) :
    ∃ v : (A.sec n).C.triCat → E, IsCharge v ∧
      (∀ x, ‖v x‖ ≤ b * ((A.sec n).P.price z).mass x) ∧
      ∀ x, v ((A.grow m n).obj x) = w x := by
  obtain ⟨R,e,_,s⟩ := Density.lift h le (mirror (j.mono h le) hz) (mirror j hz)
  exact (mirror (j.mono h le) hz hz).extension (s hz) e hw bw

end Ready
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
