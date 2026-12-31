module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dictionary
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Gauge
import OAI.NumberTheory.Langlands.MGL.BasicMap

/-!
# Diagonal pins via the dictionary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}

open Tori MGL _root_.OAI.NumberTheory.Langlands.Witt

private def groundMap {G : Wall.Ground} (F : Wall.FieldOver G) :
    Laurent G.p G.k →+* F.Frame :=
  Frame.of.comp (Laurent.map (algebraMap _ (unitBall F.K)))

lemma pins [HaveDictionary] (l : S.Scope p) : l.Pins := by
  intro D inv
  refine ⟨_,l.dict.localize_rise _,?_⟩
  funext σ
  let f := groundMap l.field
  let g := f.comp (l.dict.emb σ).toRingHom
  change MGL.map f (J.gauge (l.rise (l.part D)) σ) =
    MGL.diag (fun i => pu ^ D σ i)
  rw [l.dict.gauge_rise, l.part_above D inv σ]
  change MGL.map g (MGL.diag (fun i => (l.above σ).pUnit ^ D σ i)) = _
  rw [MGL.map_diag]
  refine congrArg _ (funext fun i => ?_)
  have h : Units.map g.toMonoidHom (l.above σ).pUnit = pu := Units.ext (by
    rw [pu_val]
    exact map_natCast g p.val)
  exact (map_zpow (Units.map g.toMonoidHom) _ _).trans (congrArg (· ^ D σ i) h)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
