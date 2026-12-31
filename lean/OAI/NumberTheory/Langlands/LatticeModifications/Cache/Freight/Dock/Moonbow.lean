module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Haze
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Dance
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-! Dance at the dock. A vacant-support walk through the lunar aglet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas Gear Stereo
open _root_.CategoryTheory
namespace Dock

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {r : Recipe U (x.lamp m) M}
  (H : h.Listed p s σ r)

open Wharf Atoll

variable {l l' : Aglet I} {R : Region (x.machine m)}

include H in
theorem moonbow (u : h.Moon l) (v : h.Moon l') (eq : l.width = l'.width)
    (bank : BankZone U R) :
    ∃ z : Tour (Leap (x.machine m)) l l', z.Nodes (fun a => h.Moon a ∧ a.width = l.width) ∧
      z.All fun f => f.Rises U R :=
  let ⟨_,g⟩ := H.valid.gy
  dance (H := h.hedgeY) g.aboard.stock g.scenery.rolesSeed.has
    g.aboard.toFoundation.wealth bank u v eq

variable {T : Type} {f : Filter T} {Z : Heart}

theorem nudgeMoon [TowKit] {a : (L H).Fife f Z} (o : FluteOpen a)
    (reg : (L H).b.Regular a)
    (u : h.Moon l) (v : h.Moon l') (eq : l.width = l'.width) :
    Nonempty (NudgeS a false (l.root _) (l'.root _)) :=
  let r := rigL H
  let ⟨_,n,m⟩ := moonbow H u v eq r.gapOk
  let c := (soundL H).calm r reg (Flute.boards o)
  ⟨c.nudgeS false (lunarWaltz n m r.gap_le o) (r.gap_sep.mono fun _ h => h.symm)⟩

theorem nudgeLoad [Haul.Ready] [Crosswind]
    (Ω : M) {P Q} (u : Load H Ω l P) (v : Load H Ω l' Q)
    (eq : total h l P = total h l' Q)
    {a : (Dock.R H).Fife f Z} (reg : (Dock.R H).b.Regular a) (board : a.Boards (rigR H).sale) :
    Nonempty (NudgeT a true (l.root _) P (l'.root _) Q) := by
  refine ((soundR H).calm (rigR H) reg board).getT true (rigR H).gap_sep
    ⟨u.moon.root,u.hot⟩ v.moon.root eq ?_
  exact congrArg₂ (· * ·) ((lunar_rank U l).trans (lunar_rank U l').symm)
    (u.rank.trans v.rank.symm)
