module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Gale
public import OAI.NumberTheory.RankCircuits.XL.Auto.Central
public import OAI.NumberTheory.RankCircuits.XL.Auto.GermAPI
public import OAI.NumberTheory.RankCircuits.XL.Classic.Signal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Gal North
open scoped Matrix

namespace Tack

variable {p q : Nat.Primes} {W : GRep p}

open Auto Filter

variable {V : Type} [AddCommGroup V] [DistribMulAction QG V]
    [Module ℤ_[p] V] [SMulCommClass QG ℤ_[p] V]
    [DistribMulAction GQ (Sect V)]
    [SMulCommClass GQ GA (Sect V)]
    [SMulCommClass GQ ℤ_[p] (Sect V)]

theorem Braid.signal [Germs] (b : Braid W (Sect V)) (hi : W.Irred)
    (dg : Diagnostic p W.trFr)
    {A : Classic.Atlas} (ha : A.Everywhere W)
    (hz : ∀ᶠ q in cofinite, Puff p (Sect V) q (Zq q))
    (hr : ∀ z (v : V), QG.scalar z • v = v)
    {loop : V → (QG → Divs p) → Prop} (h : LoopLaw p loop) :
    Classic.Signal p W.trFr := by
  let f := SymH.bridge p W.trFr loop
  have hf : SymH.IsBridge _ _ loop f := Germs.bridge dg h
  have hs := b.sparks hi ha hz
  obtain ⟨B,hB⟩ := large_iff.mp hs
  obtain ⟨N,hN,hl⟩ := b.level
  refine ⟨dg,N,B,1,hN,fun n hn => ?_⟩
  obtain ⟨k,v,h0,h1⟩ := b.exact_order hn
  have hc : Centered (b.send k v) :=
    centered_of_Zq ((b.send k v).scalar_fix hr) (hs.mono (fun _ h => (h k v).1))
  obtain ⟨x,hx⟩ := (hf.image (b.send k v)).mpr
    ⟨hc,Localized.of_eigen (hs.mono (fun _ h => (h k v).2))⟩
  have hx' : Fixed (Level.full N) x :=
    (fixed_map_iff f hf.shift hf.injective).mp (by rw [hx]; exact hl k v)
  refine ⟨x,⟨fun q _ => hx' q,.inl (hx' p)⟩,hf.injective (by rw [map_nsmul,hx,map_zero,h0]),
    fun h => h1 (by rw [← hx, ← map_nsmul,h,map_zero]),fun q hq => hf.injective ?_⟩
  rw [map_Hec q f hf.shift,map_smul,hx,(hB q hq k v).2]
