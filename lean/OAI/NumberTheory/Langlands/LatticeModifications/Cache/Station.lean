module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StationLaw.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.SewProof
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Strap
import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic

/-!
# Combined station activation
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open DG Supply PIT Emission Cuisine Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {t : Twin} {m : S.Records} {h : Perch x U t.fx t.fy m}
  {M : Type} [GeneralizedBooleanAlgebra M]
  {p : x.Buttons} {s : ℕ → ℕ}
  {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M} {l : Aglet I}

variable [DayLaw] [SealLaw] [Shuttle.TicketLaw] [StoveLaw]

attribute [local irreducible] DGCat.instCategoryObj DGCat.Obj.h Nick.post Nick.pre


lemma Opened.funded {c : Trolley h M}
    (op : Opened p s σ c) {fee} (g : Pane.Free σ c fee) [RoofLaw] :
    c.Funded where
  sewn := c.sewn op.market.valid op.wrap.fire.realizes
  realizes := op.wrap.fire.realizes
  complete := (op.fiscal g).complete
  funds v p q hv hq := ⟨_, ((op.fiscal g).purse v p q hv hq).funds⟩
  value {_ _} _ _ _ b hv hw hq := (op.fiscal g).value _ _ _ _ b.2.1 b.2.2 hv hw hq
  ticket := op.wrap.day.voucher
  tracksX := Stand.tracks
  tracksY := Stand.tracks
  peg := Perch.peg op.wrap.day.hinge op.market.valid.fasten
  id := h.program_id
  root p _ := by
    have k := op.market.valid
    obtain ⟨_, hz⟩ := Scene.tube_nonempty t.fx.cone
    obtain ⟨_, hw⟩ := Scene.tube_nonempty t.fy.cone
    exact c.root ((StoveLaw.stove (k.hearth hz)).works (stand_complete k.gy hw))
      (op.wrap.fire.pilot hz hw) k.fasten p

omit [Serre.Available] in
theorem stationLaw [PlusLaw] : StationLaw where
  funded k moon Ω := by
    obtain ⟨_,g,_⟩ := k.live
    exact (PlusLaw.opens k moon Ω).funded g

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
