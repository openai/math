module

public import OAI.NumberTheory.Transcendence.Groups.Root.PiSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CocharDefs

/-!
# Independence of class and D of the choice of Hodge cocharacter
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n : Type} [DecidableEq n] [Fintype n] [Root.PiTheory]

lemma Root.Frame.dGroup_eq_of_class {G : Subgroup (GL n ℂ)}
    (hG : DefinedOver ℚ (SetLike.coe G)) (F : Root.Frame G)
    {μ ν} {x} (hμ : F.IsClass μ x) (hν : F.IsClass ν x) :
    F.dGroup μ = F.dGroup ν := by
  obtain ⟨_,_,hd⟩ := ((Root.PiTheory.properties F).galois hG).2
  exact (hd _ _ hμ).trans (hd _ _ hν).symm

variable {K : IntermediateField ℚ ℂ} {I : Type} {X : RSys K I n} {h : HT → I}

lemma RSys.IsMHS.independent_class (hX : X.IsMHS h) (hc : CocharacterClass)
    (F : Root.Frame (X.mt h)) (x)
    (hx : F.IsClass (fun t => X.T (h (t, 1))) x)
    (ν : ℂˣ →* GL n ℂ) (hmem : ∀ t, ν t ∈ X.mt h) (hs : GrSplitting (X.F h) ν) :
    F.IsClass ν x ∧ F.dGroup ν = F.dGroup (fun t => X.T (h (t, 1))) := by
  obtain ⟨μ,he,-,hu⟩ := hc X h hX
  obtain ⟨g,hg,hν⟩ := hu ν hmem hs
  have hl : F.IsClass ν x := by
    rw [funext hν, ← funext he]
    exact (Root.PiTheory.properties F).conjugate hx hg
  exact ⟨hl, F.dGroup_eq_of_class (X.definedOver_mt h) hl hx⟩

end OAI.NumberTheory.Transcendence.Groups
