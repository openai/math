/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Close.Charge
public import OAI.NumberTheory.RankCircuits.Pas.Close.Soft
public import OAI.NumberTheory.RankCircuits.Glissando.Relative

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096
namespace Assembly.Cab
variable [PlaceAPI]
open Shore
variable {z : Archive} {s : Slot} {p : HPrime} {q r : HParam}
variable {m e : ℕˢ} {t : ℤˢ}
local notation "Axis" n:max => HP z.Spect (HFin n)


variable (F : Cab z) (hs : s.Good gS)

private def issue (F : Cab z) (hs : s.Good gS) (hq : NS q) (hr : NS r)
    {f : (z.main.X s).Aut} (hf : Neat f) (b : Billed m f (Q 10000000)) :
    Ticket z s (turnRate m) where
  src := F.ret q
  tgt := F.ret r
  dawnSrc := F.dawn_ret hq
  dawnTgt := F.dawn_ret hr
  f := f
  stable := ((F.lamp_stable (by trop only [hs]) hq).move (by trop only [hs]) (by trop only) hf).stable
  cost := b


variable [SQ.Passage]
variable (hn : s.ell ≺ 1) (hm : Range m)
variable {S : HFinset hPrimes}
include hs hn hm

local notation "X" => F.lamp s q
local notation "Y" => F.lamp s r
local notation "emb(" k ")" => z.main.engrave s k (seep m k)

/-- Rebated short toll. -/
lemma toll_paid (x : Axis m) (hq : NS q) (pool : Pas.Pool S) :
    ∃ p ∈ S,
      Soft (F.shortToll s q x) (bite (emb(p) (F.furl s x m • X)) (emb(p) X)) := by

  let a := F.issue hs hq hq (F.neat_furl s x m)
    (F.furl_bill hs hm x (turn_size hm.limit)).1
  obtain ⟨p,hp,u,hu,g⟩ := Glissando.relative z hs hn hm.priced a a pool
  refine ⟨p,hp,Soft.of_square (by trop only) ⟨u,hu,?_⟩⟩
  change u * a.cold ^ 2 ≤ₐ[2] a.hot p ^ 2
  rw [mul_add] at g
  trop only [g]


lemma turn_paid (x : Axis m) (ht : Turn t) (hq : NS q) (hr : NS r) (pool : Pas.Pool S) :
    ∃ p ∈ S,
      Soft ((F.furl s x t • X).nd Y) ((emb(p) (F.furl s x t • X)).nd (emb(p) Y)) := by
  have c := F.caravan_furl hm.vol x ht
  obtain ⟨d₁,d₂⟩ := F.furl_bill hs hm x ht
  let a := F.issue hs hq hr (c.neat s) d₁
  let b := F.issue hs hr hq (c.inv.neat s) d₂
  obtain ⟨p,hp,u,hu,g⟩ := Glissando.relative z hs hn hm.priced a b pool
  refine ⟨p,hp,Soft.of_square (by trop only) ⟨u,hu,?_⟩⟩
  have c₀ : bite Y (F.furl s x t • X) = b.cold := by
    rw [← bite_smul (F.furl s x t)⁻¹, inv_smul_smul]; rfl

  have c₁ : bite (emb(p) Y) (emb(p) (F.furl s x t • X)) = b.hot p := by
    change _ = bite (emb(p) ((F.furl s x t)⁻¹ • Y)) (emb(p) X)
    have h := hold_seep z hm (pool.inPacket hp) hs
    rw [c.engrave h.landing,c.inv.engrave h.landing]
    simpa only [inv_smul_smul] using
      (bite_smul (h.deck.roll F.torch x (back z.Spect t))⁻¹ (emb(p) Y)
        (h.deck.roll F.torch x (back z.Spect t) • emb(p) X)).symm
  rw [nd_bite, nd_bite,c₀,c₁]
  exact g
