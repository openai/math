/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Boiler.Base
public import OAI.NumberTheory.RankCircuits.Pas.PacketLane

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly
set_option synthInstance.maxSize 4096

variable {z : Archive} {s : Slot} {p : HPrime} {e : ℕˢ}

/-- Conditions for working in VL at depth e. -/
@[trop_unfold] def Hold (z : Archive) (s : Slot) (p : HPrime) (e : ℕˢ) :=
  s.Good gS ∧ InPacket p ∧ (e:ℝˢ) ≤ volLong ∧
    1 ≼ₐ[Q 20000000] z.main.fare p e

lemma InPacket.landing (hp : InPacket p) (hs : z.main.Live s) :
    Landing z s p .canon :=
  ⟨hs,hp.has _,hp.test _,by trop only⟩


namespace Hold

variable (h : Hold z s p e)
include h

lemma good : s.Good gS := h.1
lemma packet : InPacket p := h.2.1

lemma landing : Landing z s p .canon := h.packet.landing (by trop only [h.good])

lemma le : e ≤ volLong := by exact_mod_cast h.2.2.1

attribute [local trop_trigger hintCast] hintCast_hnatCast

lemma vaulted : z.main.Vaulted pin s p e := by
  have hm : pin.Mod (z.main.fare p e) := by trop only [h.packet,h.2.2.1]
  exact ⟨⟨by trop only, by trop only [h.good], h.packet.has _, by trop only [h.packet], hm, by rw [z.main_n]; trop⟩,
    by trop only [h.good], by trop only [h.2.2.2]⟩

variable [PlaceAPI]

abbrev deck := h.landing.vaultDeck e


variable (F : Cab z) {q : HParam} (hq : NS q)

def boiler (h : Hold z s p e) (F : Cab z) {q : HParam} (hq : NS q) : Cab.Boiler F h.deck where
  s := s
  d := h.landing
  good := h.good
  e := e
  limit := h.le
  depth := h.landing.vl_depth e
  logp := by trop only [h.packet]
  fare := h.2.2.2
  size := by
    have r := h.vaulted.volume
    rw [← Scale.res_mul (by trop only [h.vaulted]) (by trop only [h.good])] at r
    rw [← h.vaulted.volume_eq]
    trop only [r,h.vaulted.volume_large]
  f := z.main.vl s p e
  surj := z.main.vl_surjective s p e
  link := h.landing.link_vl e
  q := q
  ns := hq
  mult := 1
  bound := by trop only

lemma steam : (h.boiler F hq).steam = z.main.engrave s p e (F.lamp s q) := Flag.scale_one _


include hq
lemma skid :
    Skid (z.main.G.res (Q 1600)) h.deck.helm (h.deck.gun F.torch)
      (z.main.engrave s p e (F.lamp s q)) :=
  h.steam F hq ▸ (h.boiler F hq).skid
