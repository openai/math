module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Spectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Lounge

/-!
# Framed bills at the treasury
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open AG Supply Wall FieldSetup MGL Filigree

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p}

variable {H : Bank l} {F : Face}

namespace Mint
variable (v : Mint H)

/-- The coupon on an actual pledge point. -/
def toll (n : ℕ+) (x : H.q.Pair) : ℝ :=
  v.coupon n (H.k.province.site H.q x)

variable {v} {A : ℚ}

/-- Bound everywhere (not just actual points). -/
lemma Backed.bounds (h : v.Backed F A) (o : H.rise.Ordinary) (n : ℕ+) (s) :
    v.coupon n s ∈ Icc 0 (horizon H n) := by
  obtain ⟨X,e,he⟩ := (h.trade n).issue h.coin
  have hx := H.k.ordinary o X
  rw [coupon, H.k.coupon_eq (h.trade n) hx he]
  refine ⟨(H.k.fee_nonneg _ _ _).mpr ((h.trade n).eff he).effective s, ?_⟩
  have hi := (H.k.fee_nonneg X hx _).mpr ((h.trade n).below he).effective
  rw [map_sub, sub_nonneg, map_nsmul] at hi
  refine (hi s).trans (le_of_eq ?_)
  erw [Crown.fee, H.k.B.fee_scalar, Pi.smul_apply, nsmul_eq_mul]
  rfl

variable (v)

/-- Toll-transfer pledge. Contact direction is source to destination.
For use with reversed payment-containment direction. -/
def Carries (u : Mint H) (w : S.clock.Panel → ℝ) (f : Offset S.n K) (θ : ℝ) :=
  ∀ (n : ℕ+) ⦃d⦄, 0 < d → ∀ ⦃x x' : H.q.Pair⦄, x.Link x' w d f →
    min (θ * d) (v.toll n x) ≤ u.toll n x'

end Mint

def Fast (q : l.Quake) (w : S.clock.Panel → ℝ) (θ : ℝ) :=
  ∀ i, θ ≤ (q.shape.arr false).boxSpeed p w i

lemma link_inv {q : l.Quake} {x y : q.Pair} {w d f} (h : x.Link y w d f) :
    y.Link x w d f⁻¹ := by
  rw [Scope.Quake.Pair.link_iff] at *
  exact ⟨by rw [map_inv, inv_inv, h.1, smul_inv_smul], Tags.String.Contact.symm h.2⟩

/-- The Mint of a framed fan map. -/
def letter (H : Bank l) (L : Lounge H.rise) (s : S.FanMap) (c : L.Seal) : Mint H :=
  ⟨L.weave, c, s.coin l⟩

/-- Bank eligibility for sending beacon bills via actual beta readings. -/
structure Relay (H : Bank l) : Prop where
  ordinary : H.rise.Ordinary
  usable : H.D.A.Usable
  stamps : H.stamps = beta H.rise
  fits : H.D.Fits H.stamps

lemma Relay.fits_beta (h : Relay H) : H.D.Fits (beta H.rise) :=
  h.stamps ▸ h.fits

lemma Relay.peak (h : Relay H) : Filigree.peak H.rise = H.q := by
  change H.rise.solo (beta H.rise) = _
  rw [← h.stamps]

section
variable [HaveLocale] {L : Lounge H.rise} {s : S.FanMap} {c : L.Seal}

/-- Backing for a framed mint. -/
lemma Relay.backed (h : Relay H) {r} (hl : L.weave.Ready r)
    {A} (ha : Spectrum H.rise L.weave.aperture H.sched F A) :
    (letter H L s c).Backed F A where
  coin := ⟨s.clopen_coin l, s.fixed_coin l⟩
  trade n := hl.trade H.D.A _ n h.usable H.k.epoch
  spectrum := ha

lemma Relay.read (h : Relay H) {r} (hl : L.weave.Ready r) (hc : L.Aligned s c)
    (n : ℕ+) (x : (Filigree.peak H.rise).Pair) :
    (letter H L s c).coupon n (H.k.province.site _ x) =
      L.toll s (horizon H n) x := by
  have coin : H.D.A.D.Coin (s.coin l) := ⟨s.clopen_coin l, s.fixed_coin l⟩
  have tr := hl.trade H.D.A c n h.usable H.k.epoch
  refine (H.k.coupon_read h.ordinary tr coin h.fits_beta (Coil.beta p)
    (fun _ => rfl) x).trans ?_
  exact hc s Set.Subset.rfl (s.represents_coin l) _ (horizon_pos H n) _ _

lemma Relay.carries (h : Relay H) {r} (hl : L.weave.Ready r)
    (hm : (Filigree.stage H.rise).Mist L.W)
    {s' c'} (hc : L.Aligned s c) (hc' : L.Aligned s' c')
    {w θ} (hf : Fast H.q w θ) {f} (hs : s.Slides s' f) :
    (letter H L s c).Carries (letter H L s' c') w f θ := by
  intro n d hd
  unfold Mint.toll
  rw [← h.peak]
  intro x y link
  rw [h.read hl hc, h.read hl hc']
  exact hs.ferry hm hf hd.le link _

end

/-- A sufficient speed bound expressed just on the native panels.
The restriction by `1` covers also an empty leg list's dummy first weight. -/
lemma fast_of_panel {q : l.Quake} {w : S.clock.Panel → ℝ} {θ : ℝ} (ht : θ ≤ 1) (hn : 0 ≤ θ)
    (h : ∀ i, θ ≤ w i) : Fast q w θ := by
  let a := q.shape.arr false
  let w := w ∘ a.panelEquiv
  change ∀ i, θ ≤ a.profile.boxWeight p w i
  rintro (i|i)
  · refine Fin.cases ?_ (fun j => ?_) i
    · rcases a.profile.boxWeight_frame p w with ⟨-,e⟩ | ⟨j,-,e⟩
      · rwa [e]
      rw [e]
      calc
        _ ≤ 1 * θ := by rw [one_mul]
        _ ≤ _ := mul_le_mul (by exact_mod_cast p.prop.one_lt.le)
          (h _) hn (Nat.cast_nonneg _)
    · rw [Profile.boxWeight_succ]
      exact h _
  · exact h _


end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
