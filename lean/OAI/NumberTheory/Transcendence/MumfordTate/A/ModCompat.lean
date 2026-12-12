module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.FiniteAdelic
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtActionMod

/-! Identification of finite-level and adelic actions used in the algorithm. -/

namespace OAI.NumberTheory.Transcendence.Effective.FiniteGal
open Cell

public theorem ModCompat.assemblyStep [ArtinKit] [EtActionFacts] : ModCompat where
  exists_lift X i K σ m _ :=
    X.exists_modTrans_lift lands lands (DFunLike.congr_fun (lands.gal σ .rat)) i m
  entry := by
    intro X i K _ _ _ b hb σ m _ _ _ h _ hx
    exact X.etAction_mod_entry lands .rat hb σ m h hx

end OAI.NumberTheory.Transcendence.Effective.FiniteGal
