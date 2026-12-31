module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Scaffold
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.RigLeg

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance

open AG Lab Filter Plaques

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]


lemma Edition.Valid.scaffold [PlateauAPI R]
    {E : A.Edition σ} (v : E.Valid) (b : A.Body) (a : A.Armed)
    (lit : ∃ X : A.Rig, E.ok X.cell) :
    E.chart.Scaffold where
  ample := by
    have : Nonempty A.Rig := ⟨lit.choose⟩
    have : IsDirectedOrder A.Rig := ⟨a.upper⟩
    infer_instance
  active := by
    obtain ⟨X,x⟩ := lit
    filter_upwards [eventually_ge_atTop X] with Y h
    obtain ⟨i⟩ := h
    exact v.active b (v.up x i.cell)
  runs {X} h := Eventually.of_forall fun Y g i => by
    refine ⟨(Into.refl E).leg b v h g i,?_,rfl⟩
    have m : Counter.Refine.Nice (P := E.chart.q X) (Q := E.chart.q Y)
        i.cell.transplant :=
      ⟨b.ok _,fun w => (v.pull i.cell h.ok w).symm⟩
    exact Counter.Map.Subway.of_refine m

lemma Edition.Valid.scaffold_heat [PlateauAPI R] [ScreenAPI R]
    {E : A.Edition σ} (v : E.Valid) (b : A.Body) (a : A.Armed)
    {H : A.Heat} (hv : H.Valid) (s : E.Sends H) :
    E.chart.Scaffold := by
  obtain ⟨X,x,-⟩ := hv.rig b 0
  exact v.scaffold b a ⟨X,s _ x⟩

lemma scaffold [PlateauAPI R] {d : Dial S σ} (b : A.Body) (a : A.Armed) (hd : d.Valid) :
    (A.alcove d).Scaffold := by
  obtain ⟨X,-⟩ := a.upper_many (fun _ : Empty => by contradiction)
  exact (chamber_valid b hd).scaffold b a ⟨X,True.intro⟩

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
