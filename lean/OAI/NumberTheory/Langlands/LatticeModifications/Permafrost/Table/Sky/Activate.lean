module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Press
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Lead
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.BlazeLaw.Blaze

/-! # Issuing chamber portfolios from medallions and fires -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum


variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]

theorem issue [Medallion.API] (burn : Sponge.BlazeLaw) {T : Table g f U} {H : T.Sky}
    (h : H.Activated) : H.Issued := by
  have a := Medallion.API.mint h.minted T.c h.up
  obtain ⟨q₀,hq₀⟩ := h.someY
  have b := a.coin (h.coined hq₀)
  refine {
    toCool := h.toCool
    spool := a.dayY.spool
    x := a.right
    y := a.left
    xp := b.right
    yp := fun e _ hy => (a.coin (h.coined hy)).left e
    dayX := a.dayX
    dayY := a.dayY
    nightX := b.nightX
    nightY := fun hy => (a.coin (h.coined hy)).nightY
    plays := fun x y => a.plays y x
    playsX := fun u y => b.playsX y u
    playsY := fun hy x v => (a.coin (h.coined hy)).playsY v x
    pullX := fun _ y _ _ _ j => b.pullX y j
    pullY := fun hy x _ _ _ _ s => (a.coin (h.coined hy)).pullY s x
    cap := ?_
    flames := ?_
  }
  · intro p e hy x y u v i k j l s t ω δ wall
    have cap := h.cap p hy _ _ _ _ _ wall
    exact (a.coin (h.coined hy)).cap s t cap
  · intro e x y
    have := h.ci
    obtain ⟨w,v,xw,yv,pos,fires⟩ :=
      burn h.inert h.ready h.sound h.minted.good h.area_add h.area h.rates.positive.le
        h.bonfire y x (fun r _ _ => T.fee r) (T.m + T.m)
    exact ⟨w,v,xw,yv.live,pos,fires⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky
