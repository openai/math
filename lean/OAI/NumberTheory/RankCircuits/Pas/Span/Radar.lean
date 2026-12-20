/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Span.Slope

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096
namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive}
open Shore
variable {F : Cab z} {s : Slot} {p : HPrime} {q r : HParam}

structure Radar (F : Cab z) (s : Slot) (p : HPrime) (q : HParam) : Prop where
  good : s.Good gS
  narrow : s.ell ≺ 1
  packet : InPacket p
  ns : NS q
  signal : Signal (F.ret q) s p

lemma catches (F : Cab z) (hs : s.Good gS) (hn : s.ell ≺ 1) (hq : NS q) :
    ∃ S, Pas.Pool S ∧ ∀ p ∈ S, F.Radar s p q := by
  obtain ⟨B,c,v⟩ := (F.dawn_ret hq).signals hs
  have pos : (0:ℝˢ) ≤ HFinset.card B := by standardize; positivity
  refine ⟨_,pool_packet.erase (T:=B) (by trop only [c,pos]), fun p hp => ?_⟩
  obtain ⟨h,b⟩ := HFinset.mem_sdiff.mp hp
  exact ⟨hs,hn,inPacket p h,hq,v p (by trop only [inPacket p h]) b⟩

namespace Radar
variable (h : F.Radar s p q)

include h
lemma hold (i : Shore) : Hold z s p i.deep := i.hold z h.good h.packet
abbrev deck := (h.hold .inside).deck


variable {u : SlotDriver z} {w : DeckDriver z}

local notation "emb(" t "," i ")" => z.main.engrave t p i
local notation "γ" => z.main.G.res gS.v
local notation "Ω" => z.main.G

lemma direct (k : F.Radar s p r) {j : ℕˢ} (jump : Jump p j) (c : Caravan u w) :
    ∃ L T, Arrival z L T s p j ∧
      (w _ _ (h.deck.retag j) • emb(s, inside.deep) (F.lamp s q)).nd
         (emb(s, inside.deep) (F.lamp s r)) ≤ₐ[γ]
        (u L • F.lamp L q).nd (F.lamp L r) := by
  let D : Duo F := ⟨⟨_,h.ns,_,c.toConvoy⟩, ⟨_,k.ns,_,Convoy.one z⟩⟩
  obtain ⟨L,T,a,e⟩ := D.downgrade h.good h.packet ⟨h.signal,k.signal⟩ jump
    (u:=u) (v:=fun _ => 1) ⟨c,Caravan.one z⟩
  refine ⟨_,_,a, ?_⟩
  dsimp only [D,Duo.tag,Duo.reach,Duo.cold,Voice.tag,Voice.reach,Voice.cold] at e
  rw [one_smul,one_smul] at e
  exact e

lemma thicker (k : F.Radar s p r)
    {t} (h' : F.Radar t p q) (k' : F.Radar t p r)
    (band : s.I = t.I) (le : s.t ≤ t.t)
    (c : Caravan u w) :
    (emb(s, inside.deep) (u s • F.lamp s q)).nd (emb(s, inside.deep) (F.lamp s r))
      ≤ₐ[γ]
    (emb(t, outside.deep) (u t • F.lamp t q)).nd (emb(t, outside.deep) (F.lamp t r)) := by
  let D : Duo F := ⟨⟨_,h.ns,_,c.toConvoy⟩, ⟨_,k.ns,_,Convoy.one z⟩⟩
  have e := D.deepen h.good h.packet ⟨h.signal,k.signal⟩ h'.good ⟨h'.signal,k'.signal⟩ band le
  dsimp only [D,Duo.reach,Voice.reach] at e
  rw [one_smul,one_smul] at e
  rw [c.engrave (h.hold .inside).landing, c.engrave (h'.hold .outside).landing]
  exact e


omit h

lemma _root_.OAI.NumberTheory.RankCircuits.Assembly.Cab.catches_pair
    (F : Cab z) (hs : s.Good gS) (hn : s.ell ≺ 1) (hq : NS q) (hr : NS r) :
    ∃ S, Pas.Pool S ∧ ∀ p ∈ S, F.Radar s p q ∧ F.Radar s p r := by
  obtain ⟨_,a,b⟩ := F.catches hs hn hq
  obtain ⟨_,c,d⟩ := F.catches hs hn hr
  exact ⟨_,a.inter c, fun p m =>
    ⟨b p (HFinset.mem_inter.mp m).1,d p (HFinset.mem_inter.mp m).2⟩⟩
