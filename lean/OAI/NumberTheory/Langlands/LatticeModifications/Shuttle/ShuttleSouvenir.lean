module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Goal
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Loader
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverBox
public import OAI.NumberTheory.Langlands.Probe.Model

/-!
# Generation at a paid venue
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open PIT Supply Lab

variable {I : Type} {M : Machine I} {H : Hedge M} {G : Graph}

def cost (s : ℕ → ℕ) {A : Face} (ζ : A → ℂ) (t : Col → ℚ) : ℝ :=
  Probe.right (fun a => s a.val.1) ζ (Probe.real (A.pack t))

open scoped ZeroObject in
/-- Realization of raw cells, with zero fallback. -/
def engrave (H : Hedge M) (v : Viewer M) {C : DGCat.{0}} [Stable C]
    (x : H.grove.graph.Rep C.Obj) : Enh (cpx (Raw H v)) C :=
  letI : Nonempty (Enh (cpx (Raw H v)) C) := ⟨0⟩
  Classical.epsilon (ReadsRaw x)

/-- Raw realization and box generation, at the direct venue on hedge H. -/
structure Souvenir (H : Hedge M) (v : Viewer M) (V : H.st.F.cone.Venue)
    (x : (H.grove.graph.box G).Rep V.C.Obj) (i : G.Obj) (s : ℕ → ℕ) : Prop where
  hinged : Hinged H v
  rest : ∀ a k (e : G.edge k k), x.map (.vertical a e) = 𝟙 _
  read : ReadsRaw (x.row i) (engrave H v (x.row i))
  whole {z} : z ∈ H.st.F.cone.tube →
    Whole (V.P.price z) (engrave H v (x.row i))
  face {A : Face} (sub : A ⊆ H.st.F) {ζ z} : A.slots = H.st.F.slots → ζ ∈ A.cone.tube →
    V.P.Redeems (A.route H.st.F ζ) z →
    FaceGoal sub (V.P.price z) (engrave H v (x.row i)) (cost s ζ)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
