/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Close.Sleep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096

namespace Assembly.Cab
variable [PlaceAPI] [SQ.Passage]
open Shore
variable {z : Archive} {s t : Slot} {F : Cab z} {p : HPrime}
variable {q r : HParam} {a b : Param}
variable {x : ℝˢ} {j : ℤˢ}
local notation "Ω" => z.main.G



section
omit [PlaceAPI] [SQ.Passage]

lemma compact_turn (hs : s.Good gS) (hx : x ≼ hsqrt s.a) : Turn (-ticks x) := by
  unfold Pas.Turn; push_cast; trop

lemma compact_divisor (hs : s.Good gS) (hp : InPacket p)
    {y : ℝ} (hx : HasSt (x / hsqrt s.a) y) :
    ∃ k : ℤˢ, (p.nat:ℤˢ) ∣ k ∧ (k / shearBase - x) ≺ hsqrt s.a ∧
      HasSt (phase s.a k) y := by
  obtain ⟨k,d,e⟩ : ∃ k : ℤˢ, (p.nat:ℤˢ) ∣ k ∧ |k - shearBase*x| ≤ p.num := by
    generalize shearBase*x = w
    standardize
    have vp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    refine ⟨p.val * ⌊w/p.val⌋,dvd_mul_right ..,?_⟩
    push_cast; rw [abs_le]
    constructor
    · linarith [(div_lt_iff₀ vp).mp (Int.lt_floor_add_one (w/p.val))]
    · linarith [(le_div_iff₀ vp).mp (Int.floor_le (w/p.val))]
  have r : k / shearBase - x ≺ hsqrt s.a := by
    rw [div_sub' (by trop only)]
    trop only [e,hp,hs]
  refine ⟨k,d,r,?_⟩
  have i : phase s.a k - x/hsqrt s.a = (k/shearBase-x)/hsqrt s.a :=
    (sub_div ..).symm
  trop only [hx,r,i]


lemma compact_fade (hs : s.Good gS) (h : j / shearBase - x ≺ hsqrt s.a) :
    drive * ((-ticks x:ℤˢ):ℝˢ) + j ≺ shearBase * hsqrt s.a := by
  have e : drive * ((-ticks x:ℤˢ):ℝˢ) + j =
      shearBase * ((j/shearBase-x) - (ticks x * Pas.tick - x)) := by
    push_cast; unfold Pas.tick
    field_simp [show shearBase ≠ 0 by trop only]
    ring
  trop only [h,e,hs,ticks_phase x]
end


omit [SQ.Passage] in
lemma glide_furl (F : Cab z) (s) (x) :
    F.glide s x = F.furl s F.air.home (-ticks x) := by
  rw [glide,Torch.swing_eq,furl,
      show back z.Spect (-ticks x) = tickMany (iconst _ x) by standardize; funext; simp]


variable {e : ℕˢ}
local notation "emb" => z.main.engrave s p e

namespace Sonar
variable (h : F.Sonar s p e q)
include h

lemma glide_match (thin : Thin volLong p e) (hx : x ≼ hsqrt s.a)
    (div : (p.nat:ℤˢ) ∣ j) (fade : j / shearBase - x ≺ hsqrt s.a) :
    Mist 2 (emb (F.move s x q))
      (emb (F.torch.gun s (iconst _ j) • F.lamp s q)) := by
  rw [move, F.glide_furl]
  exact h.tick_match _ thin (compact_turn h.good hx) div (compact_fade h.good fade)


lemma glide_echo (g : F.Sonar s p e r)
    (thin : Thin volLong p e) (hq : Near q a) (hr : Near r b)
    {y : ℝ} (hx : HasSt (x / hsqrt s.a) y) :
    (emb (F.move s x q)).nd (emb (F.lamp s r)) ≤ₐ[2]
      (Ω).ofReal (echo z a b y) := by
  obtain ⟨_,d,f,c⟩ := compact_divisor h.good h.packet hx
  exact ((h.glide_match thin (by trop only [hx]) d f).nd (.refl _)).le.trans
    (h.echo_vault g hq hr d c)


end Sonar


lemma choose_echo (F : Cab z) (hs : s.Good gS) (hn : s.ell ≺ 1)
    (hq : Near q a) (hr : Near r b)
    {y : ℝ} (hx : HasSt (x / hsqrt s.a) y) :
    (F.move s x q).nd (F.lamp s r) ≤ₐ[2] (Ω).ofReal (echo z a b y) := by
  obtain ⟨_,pool,c⟩ := F.catches_pair hs hn ⟨_,hq⟩ ⟨_,hr⟩
  have t := compact_turn hs (x:=x) (by trop only [hx])
  obtain ⟨p,hp,h⟩ := F.turn_paid hs hn range_long F.air.home t ⟨_,hq⟩ ⟨_,hr⟩ pool
  rw [← F.glide_furl, ← move] at h
  obtain ⟨g,k⟩ := c p hp
  exact (h.trans (Soft.direct ((g.seeping range_long).glide_echo (k.seeping range_long)
    (thin_seep range_long g.packet) hq hr hx))).firm (by rtrop only) (by trop only)


lemma choose_thicker (F : Cab z) (hs : s.Good gS) (hn : s.ell ≺ 1)
    (ht : t.Good gS) (band : s.I = t.I) (le : s.t ≤ t.t)
    (hq : NS q) (hr : NS r) (hx : x ≼ hsqrt s.a) :
    (F.move s x q).nd (F.lamp s r) ≤ₐ[2] (F.move t x q).nd (F.lamp t r) := by
  have ht' : t.ell ≺ 1 := by rwa [Slot.ell, ← band]
  have bound := F.choose_echo ht ht' hq.choose_spec hr.choose_spec (x:=x)
    (has_sts (by rw [Slot.a, ← band]; trop only [hx]))
  apply Soft.firm _ (by rtrop only [bound]) (by trop only)
  rw [move,move,F.glide_furl,F.glide_furl]
  obtain ⟨_,pool,c⟩ := F.catches_pair hs hn hq hr
  obtain ⟨_,pool',c'⟩ := F.catches_pair ht ht' hq hr
  have u := compact_turn hs hx
  obtain ⟨p,hp,h⟩ := F.turn_paid hs hn range_long F.air.home u hq hr (pool.inter pool')
  obtain ⟨j,k⟩ := c p (HFinset.mem_inter.mp hp).1
  obtain ⟨v,w⟩ := c' p (HFinset.mem_inter.mp hp).2
  have j₀ := j.seeping range_long
  have k₀ := k.seeping range_long
  have a := F.caravan_furl vol_volLong F.air.home u
  refine h.trans ((Soft.direct (j₀.inward (j₀.stable_smul (a.neat s)) k₀.stable)).trans ?_)
  have transfer := j.thicker k v w band le a

  refine Soft.trans ?_ ((v.hold outside).soft_nd ht'
    ((v.seeping range_long).stable_smul (a.neat t)) (w.seeping range_long).stable)
  exact Soft.direct (by trop only [transfer])
