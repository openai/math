module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.LitCity
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Interval.Hear
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Swatch

/-!
# Terminal activation

Activate any comparison witnessed after a move of a lit city.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.LitCity

open Topology.Langlands

open AG Mint Filter Ordnance Setting Lab
variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ α I : Type} [Finite σ] [Preorder I]
    {T : Node.Tower R.k I} {C : City S σ T} [C.Flourishes]
    {L : LitCity A α C} {b : A.ChartBook σ} {a : I} {i : C.cells a}

lemma Valid.terminate [R.Valid] (v : L.Valid b) (port : A.D.Portrait)
    {x} (ox : (L.post a).Ok x)
    {d : I} {k : C.cells d} (m : C.Move i k) :
    ∃ (z : A.Rig) (h : b.shelf.Active z)
      (j : ((L.post a).quote i (C.healthy i) x).Leg (b.quote z h) Eq LinearMap.id)
      (f : (C.q k).desk.Hom (b.q z).desk),
      (Chord.refl A σ).Reserved ((L.post a).book i x) (b.booking z) j.map ∧
      ∀ s, j.hom.script s = f.script (m.script s) := by
  have lo : IsCO (L.U a) := (v.post a).co
  have hi : IsCO (L.U d) := (v.post d).co
  have le := v.anti (City.Move.le (C := C) m)
  have col := port _ hi _ lo.isCompact
    (fun _ p _ => R.pitch_compact_coord lo.isCompact p _)
  obtain ⟨y,oy,t⟩ := Dye.Ok.child ox lo le col
  let j₀ : ((L.post a).quote i (C.healthy i) x).Leg
      ((L.post d).quote k (C.healthy k) y) Eq LinearMap.id := {
    map := m.ref.toMap
    base := rfl
    good := m.good
    lit := m.ref.lit
    run := fun h => v.hears m ox oy t h }
  obtain ⟨z,h,j,hj⟩ := (v.post d).activate k oy
  have h₀ : (Chord.refl A σ).Reserved ((L.post a).book i x) ((L.post d).book k y) j₀.map :=
    ⟨.of_refine m.nice, fun _ => v.books m ox oy t⟩
  refine ⟨z,h,j₀.thenEq j,j.hom,h₀.thenEq hj,fun s => ?_⟩
  rw [j₀.hom_thenEq,Desk.Hom.script_comp]
  rfl

end WT.LitCity
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
