module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.TwillLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Primed

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# Sleeve qualification at Weather
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open scoped Ac
open Supply Vacuum Filter Costume Dust Needle Soot CloudKitchen

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {I : Type} {U : UFrame I} {T : Theme I}
  {x : Yearly E T} {v : ∀ i, (x i).View}
  {A : T.Patch} {m n : T.Records} {R : CloudKitchen.Roll x n}
  {p : Shears U}

lemma pastShears (p : Shears U) (i : I) :
    ∀ j ∈ (({p.a} : Deck U).tray i).badges.powerset, ¬ p.scheme.Color j := by
  rintro _ hj ⟨b,hb,c⟩
  obtain ⟨a,h,e⟩ := Deck.tray_lane.mp (Tray.of_badge (Finset.mem_powerset.mp hj hb)).1
  obtain rfl := Finset.mem_singleton.mp h
  have l : p.scheme.lit b.lane = false := by rw [← e]; exact p.lit_a
  simp [l] at c

theorem qualifies [ChartKit] [TwillLaw] [LagoonLaw]
    {r : I → RateCard} {L : Ribbon K} (tempo : p.a.tempo.Valid)
    (w : Weather {p.a} p.pair A m n x v p.scheme.arity (fun j => ¬ p.scheme.Color j) L R p.dim r)
    {F : Face} (ne : F.Nonempty) (sub : F ⊆ p.a.shape) :
    ∃ vol, p.Weal (x.years v) m n R.pages F r vol ∧
      ∀ w, F.White w → 0 < vol (fun j => (w j : ℝ)) := by
  obtain ⟨vol,k⟩ := w.food (p.covers sub)
  refine ⟨vol,TwillLaw.weal ?_,fun _ => k.pos⟩
  refine
    { tempo := tempo
      nonempty := ne
      sub := sub
      equipped := ⟨_,w.equipped⟩
      spigot := w.spigot
      records := w.records
      left := w.fees
      right := w.fees_big
      old := w.oldGear (.of_forall (pastShears p))
      valid := w.stock.mono fun _ s => s.1.valid
      flat := w.stock.mono fun _ s => s.2.1
      positive := ?_
      -- like Ready.sorted in ../Supply/Sunpay
      sorted := by
        apply p.pair.epoch.eventually_iff.mpr
        filter_upwards [k.prices,(p.valid tempo).sync] with i h s
        filter_upwards [h.sorted,s] with _ a b using a.sync b
      ashes := k.ashes }
  obtain ⟨V,θ,t,eqv,lim,hot⟩ := k.traces
  apply LagoonLaw.positive (t := p.a.tempo)
  refine ⟨p.choir tempo,⟨_,p.spine,p.lit_a⟩,ne,sub,k.continuous,?_,
    Lander.pages x n,V,θ,t,t,?_,eqv,lim,hot⟩
  · exact w.stock.mono fun _ s => ⟨s.1,s.2.1⟩
  filter_upwards [w.year,w.stock] with i y s
  refine ⟨⟨rfl, fun c => y.actorKeeps ?_⟩, s.2.2⟩
  exact fun _ h => vintage_iff.mpr ⟨Finset.mem_powerset.mpr (c _ h).1,(c _ h).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
