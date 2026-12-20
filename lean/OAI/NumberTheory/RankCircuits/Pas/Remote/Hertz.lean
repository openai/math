/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Remote.Echo
public import OAI.NumberTheory.RankCircuits.Pas.Rod.Angle
public import OAI.NumberTheory.RankCircuits.Pas.Rod.Roller

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096

namespace Pas

def hertz (s : Slot) (p : HPrime) (j : ℤ) :=
  hsqrt p.num ^ j / shearBase / hsqrt s.a

variable {z : Archive} {s L T : Slot} {p : HPrime}

lemma hertz_pos (s : Slot) (p : HPrime) (j) : 0 < hertz s p j :=
  div_pos (div_pos (zpow_pos (by trop only) _) (by trop only)) (by trop only)

lemma hertz_rise (s : Slot) (p : HPrime) (j) :
    hertz s p (j+1) = hsqrt p.num * hertz s p j := by
  unfold hertz; rw [zpow_add₀ (by trop only),zpow_one]; ring

lemma hertz_low {j : ℕ} (a : Arrival z L T s p (std j)) (hn : s.ell ≺ 1)
    {x : ℝ} {k : ℤˢ} (h : HasSt (k * hertz s p j) x) :
    HasSt (phase L.a k) x := by
  unfold hertz at h; rw [zpow_natCast] at h
  have f : hsqrt p.num ^ j = hsqrt (p.num ^ std j) := by
    standardize; rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_natCast_mul (by positivity), mul_comm]
  unfold phase
  have i : HasSt (s.a / T.a) 1 := by
    have d : s.a / T.a - 1 = (s.a-T.a)/T.a := by rw [sub_div,div_self T.a_pos.ne']
    have e : std (1:ℝ) = 1 := by standardize; rfl
    trop only [a.sub,hn,s.rel_width,d,e]

  rw [f] at h
  have g : k * (hsqrt (p.num ^ std j) / shearBase / hsqrt s.a) *
       hsqrt (s.a / T.a) = k / shearBase / hsqrt L.a := by
    rw [a.pair.left]
    have hs := s.a_pos
    standardize with hs
    have hp : 0 < (p.val:ℝ)^j := by have := p.prop.pos; positivity
    rw [Real.sqrt_div hs.le,Real.sqrt_mul hp.le]
    field_simp
  rw [← g]
  simpa using h.mul ((near_real.mpr i).map' Real.sqrt Real.continuous_sqrt.continuousAt
    (show hsqrt (s.a/T.a) = _ from by standardize; rfl)).almost

local notation "cap" => Q 10000004

lemma hertz_window (hs : s.Good gS) (hp : InPacket p) (j) :
    hertz s p j ≼ₐ[cap] 1 / shearBase ∧ 1/shearBase ≼ₐ[cap] hertz s p j := by
  induction j using Int.induction_on with
  | zero => unfold hertz; rw [zpow_zero]; trop only [hs]
  | succ i ih => rw [hertz_rise]; trop only [hp,ih]
  | pred i ih =>
    have e := hertz_rise s p (-(i:ℤ)-1)
    rw [sub_add_cancel] at e
    trop only [e,hp,ih]

lemma hertz_fits (hs : s.Good gS) (hp : InPacket p) {k : ℤˢ} {j}
    (hk : k * hertz s p j ≼ 1) : (k:ℝˢ) ≼ₐ[pasFuel] shearBase := by
  trop only [hk,hertz_window hs hp j]

lemma hertz_node (hs : s.Good gS) (hp : InPacket p) (j) :
    volExtra * hertz s p j ≺ 1 := by trop only [hertz_window hs hp j]

lemma hertz_range (hs : s.Good gS) (hp : InPacket p) (j) :
    1 / hertz s p j ≼ₐ[pasFuel] Gear.direct.radius := by
  change _ ≼ₐ[_] shearBase
  trop only [hertz_window hs hp j]


end Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive}
open Shore
variable {F : Cab z} {s : Slot} {p : HPrime} {q r : HParam}
variable {a b : Param} {x : ℝ} {k : ℤˢ}

local notation "Ω" => z.main.G

namespace Radar
variable (h : F.Radar s p q)

local notation "emb" => z.main.engrave s p inside.deep
local notation "M" => F.hum h.deck Gear.direct


abbrev boiler := (h.hold .inside).boiler F h.ns


lemma echo_hot (g : F.Radar s p r) (hq : Near q a) (hr : Near r b)
    {j : ℤ} (pos : 0 < j) (i) (hk : HasSt (k * hertz s p j) x) :
    (M j i k • emb (F.lamp s q)).nd (emb (F.lamp s r)) ≤ₐ[2]
      (Ω).ofReal (echo z a b x) := by
  obtain ⟨j,hj,rfl⟩ : ∃ n : ℕ, 0 < n ∧ j = n := ⟨j.toNat,by omega,by omega⟩
  have wk : LoadsRaw (iconst z.Spect k) := .const (hertz_fits h.good h.packet hk.bdd)
  obtain ⟨L,T,bnd,d⟩ := h.direct g (Jump.stdTag h.packet hj) (Caravan.gun F.torch wk)
  have l := F.echo_low bnd.low hq hr (hertz_low bnd h.narrow hk)
  rw [show ((std j:ℕˢ):ℤˢ) = std (j:ℤ) by standardize; rfl] at d
  unfold hum; simp only [ride]
  rtrop only [l,d]


lemma steam : h.boiler.steam = emb (F.lamp s q) := (h.hold .inside).steam F h.ns

lemma pitched (hq : Near q a) :
    ∃ θ, h.boiler.Pitch .direct (hertz s p) θ (slopeCost a) := by
  obtain ⟨θ,ph⟩ := exists_phase h.deck.test
  refine ⟨θ, by trop only [h.packet], ph, hertz_pos s p, hertz_rise s p,
    hertz_range h.good h.packet, hertz_node h.good h.packet, slopeCost_nn _, ?_⟩
  intro j pos k hk
  have jp : 0 < j := pos.resolve_right (by simp)
  let x := sts (k * hertz s p j)
  have i : HasSt (k * hertz s p j) x := has_sts hk
  rw [h.steam]
  change ((M j 2 k • emb (F.lamp s q)).nd (emb (F.lamp s q))).val ≤ₐ[2] _
  have e : std (echo z a a x) ≤ std (slopeCost a * |x|) := by standardize; exact echo_speed ..
  rtrop only [e, (HasSt.of_std (slopeCost a)).mul i.abs, h.echo_hot h hq hq jp 2 i]

include h

lemma echo_finite (g : F.Radar s p r) :
    (emb (F.lamp s q)).nd (emb (F.lamp s r)) ≼ 1 := by
  have e := h.echo_hot g h.ns.choose_spec g.ns.choose_spec (j:=1) (by decide) 0
    (k:=0) (x:=0) (by push_cast; rw [zero_mul]; exact .zero)
  rw [hum,show iconst z.Spect (0:ℤˢ) = 0 by standardize; rfl, ride_zero,one_smul] at e
  rtrop only [e]


lemma echo_return (g : F.Radar s p r) (hq : Near q a) (hr : Near r b)
    (div : (p.nat:ℤˢ) ∣ k) (hk : HasSt (phase s.a k) x) :
    (emb (F.torch.gun s (iconst _ k) • F.lamp s q)).nd (emb (F.lamp s r)) ≤ₐ[2]
      (Ω).ofReal (echo z a b x) := by
  obtain ⟨θ,pitch⟩ := h.pitched hq
  have step : HasSt (k * hertz s p 0) x := by
    rw [hertz,zpow_zero,← mul_div_assoc,← mul_div_assoc,mul_one]
    exact hk
  have ret := pitch.good.return_le (emb (F.lamp s r))
    (by
      dsimp only [Boiler.roller]; rw [h.steam]; rtrop only [g.echo_finite h])
    (echo z a b x) div step (by
      intro j pos l hl
      dsimp only [Boiler.roller]; rw [h.steam]
      rtrop only [h.echo_hot g hq hr pos (chordAxis j) hl])
  dsimp only [Boiler.roller,hum,ride] at ret
  rw [show std (0:ℤ) = 0 by standardize; rfl, Deck.retag_zero, h.steam] at ret

  rw [(Caravan.gun F.torch (.const (hertz_fits h.good h.packet step.bdd))).engrave
    (h.hold .inside).landing]
  rtrop only [ret]
