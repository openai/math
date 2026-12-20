/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Glissando.Coupon
public import OAI.NumberTheory.RankCircuits.Glissando.Rates
public import OAI.NumberTheory.RankCircuits.Glissando.Lake

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Glissando


open NSA Growth ScaleSeq Square HX HX.Obj Igneous VF Pas Tally
set_option synthInstance.maxSize 4096
attribute [local trop_trigger hintCast] hintCast_hnatCast

variable {z : Archive} {s : Slot} {p : HPrime} {r : ℝˢ} {S : HFinset hPrimes}
local notation "Z" => z.main
local notation "rr" => z.main.G.res
local notation "γ" => rr pin.v
local notation "D" => Q 10000000


variable [PlaceAPI] [SQ.Passage]

local notation "X" => z.main.X s
local notation "A" => z.main.slot s 0 z.fixture.base
local notation "V(" p ")" => z.main.vault s p (shallow r p)
local notation "enc(" p ")" => z.main.engrave s p (shallow r p)

omit [SQ.Passage] in
private theorem upper (hs : s.Good gS) (L) : ((A).d L : ℝˢ) ≤ₐ[pin.v] D := by
  have h := z.fixture.base_upper (s := s) (by trop) (x := 0) (by trop) L
  trop only [h,hs]

private theorem lower (hs : s.Good gS) {o : Output z} (d : Dawn o) (t) :
    -D ≤ₐ[pin.v] ((A).d ((o.Y s).cut t) : ℝˢ) := by
  have budget := d.budget (s := s) (by trop) t
  have bound : -D ≤ ((z.vf.body s 0).d ((o.Y s).cut t) : ℝˢ) := by rtrop only [budget,hs]
  have k := (SQ.Passage.forward z.vf (s := s) (U := (o.Y s).cut t)
    (by trop) (x := 0) (by trop) (by trop only [bound])).1
  trop only [bound,k]

variable [z.main.G.Light S] (hs : s.Good gS) (hr : PriceRate r) (pool : Pool S)
    {e : ℕˢ} (room : z.main.Room pin s z.main.q e)
    (hf : 0 + z.main.fare z.main.q e =ₐ[z.main.u.v] widthBill r)
    (a : Ticket z s r)

local notation "bill" => rr (z.main.fare z.main.q e)
local notation "α" => rr s.a⁻¹
local notation "β" => rr s.b⁻¹
local notation "diff" => pot z r S * β - bill * α
local notation "U" => a.f • a.src.Y s
local notation "W" => a.tgt.Y s

include hs hr pool room hf

private theorem cutwise (t u) :
    (diff) * ((U).cut t).leak ((W).cut u) ≤ₐ[γ]
      Scale.sumOn S (fun p => ((enc(p) (U)).cut t).leak ((enc(p) W).cut u)) + 5 * rr D := by
  let c := ((U).cut t).leak ((W).cut u)
  let h := Scale.sumOn S (fun p => ((enc(p) (U)).cut t).leak ((enc(p) W).cut u))
  let : z.main.G.Light z.main.primes := z.main.g_small
  obtain ⟨k,lk,nn,total,low⟩ := coupon
    (f := a.f.hom) («D» := D) («U» := (a.src.Y s).cut t)
    (by trop only) room (by trop only [hr]) hf z.fixture.worn_base z.fixture.base_q
    (a.stable t) (a.dawnTgt.stable (by trop only [hs]) u)
    a.cost (upper hs) (lower hs a.dawnSrc t) (lower hs a.dawnTgt u)
  have sumlow : pot z r S * β * c - h ≤ₐ[γ] Scale.sumOn S k := by
    have card := card_mod z pool
    unfold pot h
    focus_sum +ae
    intro p hp
    have ip := pool.inPacket hp
    have l := low (vault z r hr hs ip).room (canon_on z ip)
    rw [z.main.cut_engrave s _ (ip.has z), z.main.cut_engrave s _ (ip.has z)]
    refine (AlmostLE.of_le ?_).trans l
    exact sub_le_sub (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (fee_weight z r hr ip).1 (by rtrop only [hs]))
        (Sub.leak_nonneg ..))
      le_rfl
  have sub := Scale.sumOn_le_of_subset (f := k) lk (pool.has z) (fun p _ _ => nn p)
  have est : pot z r S * β * c - h ≤ₐ[γ] 5 * rr D + bill * α * c :=
    sumlow.trans ((AlmostLE.of_le sub).trans total)
  change (diff) * c ≤ₐ[γ] h + 5 * rr D
  rw [sub_mul]
  trop -triggers only [est]

theorem invoice :
    (diff) * (rr s.mu * a.cold^2) ≤ₐ[γ]
      Scale.sumOn S (fun p => (V(p)).dim * a.hot p ^ 2) + err z := by
  have step := lake (by trop only) S (by trop only) (by rtrop only)
    ((a.dawnSrc.boxY s).move a.f) (a.dawnTgt.boxY s)
    (fun p => enc(p) (U)) (fun p => enc(p) W) (by legal) (by legal) (by legal)
    (cutwise hs hr pool room hf a)
  rw [Ticket.cold, ← Station.volume_X s (by trop only [hs]), Flag.ntail_sq_pond,
    mul_div_cancel₀ _ (X).volumeUnit_pos.ne']
  refine step.trans (AlmostLE.of_le (add_le_add ?_ le_rfl))
  focus_sum +ae
  intro p hp
  have vp := vault z r hr hs (pool.inPacket hp)
  rw [← vp.volume_eq]
  dsimp only [Ticket.hot]
  rw [Flag.ntail_sq_pond,mul_div_cancel₀ _ (V(p)).volumeUnit_pos.ne']

omit room hf [SQ.Passage] [PlaceAPI] in
theorem hotvol :
    Scale.sumOn S (fun p => (V(p)).dim) =ₐ[γ] pot z r S * rr s.nu := by
  have card := card_mod z pool
  unfold pot
  focus_sum +ae
  intro p hp
  have ip := pool.inPacket hp
  have vp := vault z r hr hs ip
  rw [← vp.volume_eq]
  exact vp.volume.trans ((fee_weight z r hr ip).2.1.mul_right (by rtrop only [hs]))

end OAI.NumberTheory.RankCircuits.Glissando
