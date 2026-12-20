module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Head
public import OAI.NumberTheory.RankCircuits.LT.Base.Units
public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

lemma doneGust : Gust where
  dense {K} _ _ S := by
    let f (x : ∀ r, (B K r)ˣ) : Trunk S K := fun r => x r
    have s : Function.Surjective f :=
      fun y => ⟨fun r => if h : r ∈ runs S then y ⟨r,h⟩ else 1,
        funext fun r => dite_eq_left r.prop⟩
    have e (x : Kˣ) : trunk S (Ade.diagU x) = f (fun r => B.diagU r x) :=
      funext fun _ => Units.ext (Ade.diag_apply ..)
    simp only [e]
    exact s.denseRange.comp (Ade.weakU K) (continuous_pi fun _ => continuous_apply _)

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    {S : Parcel}

lemma head_norm (t : Flight K L) :
    Tendsto t.NAU (head S) (head S) :=
  tendsto_head.mpr (fun r hr => by
    have cont : Continuous (t.NBU r) :=
      Units.continuous_map (B.continuous_normMap ..)
    have p (x) : Ade.getU r (t.NAU x) = t.NBU r (Ade.getU r x) :=
      Units.ext (Ade.normMap_apply ..)
    simp only [p]
    simpa only [map_one,Function.comp_def] using (cont.tendsto 1).comp (head_get hr))
