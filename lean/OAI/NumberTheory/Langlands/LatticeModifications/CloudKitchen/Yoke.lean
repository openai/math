module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Banquet
public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# Embroidery via Menu
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open scoped Ac
open Supply Vacuum Filter Costume Dust Needle Soot

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {I : Type} {U : UFrame I} {T : Theme I}
  {x : Yearly E T} {v : ∀ i, (x i).View}
  {A : T.Patch} {m n : T.Records} {d D : Deck U}

open Patchwork

variable {p : Mount U}

theorem under_all {h : Face} (val : p.Valid) (sub : p.F ⊆ h) :
    p.all.Under h :=
  ⟨val.all,val.choir.nonempty,
    fun _ k => by rw [val.all_shape k]; exact Finset.singleton_nonempty _,
    fun _ k => by rw [val.all_shape k]; exact sub⟩

lemma pastMount (p : Mount U) (i : I) :
    ∀ j ∈ (({p.a} : Deck U).tray i).badges.powerset, ¬ p.scheme.Color j := by
  rintro _ hj ⟨b,hb,c⟩
  obtain ⟨a,h,e⟩ := Deck.tray_lane.mp (Tray.of_badge (Finset.mem_powerset.mp hj hb)).1
  obtain rfl := Finset.mem_singleton.mp h
  rw [← e, p.tone_a] at c
  cases c

theorem Menu.banquet [ChartKit] [Serre.Available.{0}] [SewLaw]
    {r : I → RateCard} {L : Ribbon K}
    (h : Menu x v p.d A p.all r) (valid : p.Valid)
    (ok : A.OK {p.a} m) (corr : Correct E L) :
    ∃ z : p.Route (x.years v) m, Banquet x v A L r z := by
  obtain ⟨n,R,w⟩ := h p.scheme.arity (fun j => ¬ p.scheme.Color j)
    (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr p.a_all)
    ok corr (fun j o => ite_eq_right o)
  have cov : p.all.Covers p.F := by
    intro a k
    rw [valid.all_shape k]
  obtain ⟨vol,k⟩ := w.food cov
  suffices s : p.Stitch (x.years v) m n r R.pages vol by
    obtain ⟨z,weal⟩ := SewLaw.route s
    exact ⟨z,n,R,vol,w.toReceipt,weal,(fun _ => k.pos),s⟩
  refine ⟨valid,⟨_,w.equipped⟩,w.spigot,w.records,?_,
    w.oldGear (.of_forall (pastMount p)),?_,k.ashes⟩
  · exact w.fees
  · obtain ⟨V,θ,t,eqv,lim,hot⟩ := k.traces
    refine ⟨valid.choir,k.continuous,?_,
      Lander.pages x n,V,θ,t,t,.of_forall (fun _ => rfl),eqv,lim,hot⟩
    filter_upwards [w.stock] with i hw
    exact ⟨hw.1.workshop,hw.1.valid,hw.2.1,hw.1.light⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
