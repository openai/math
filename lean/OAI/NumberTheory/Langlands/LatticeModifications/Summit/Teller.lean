module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.ParlorAPI

/-! # Spend a geometric budget at an actual marker -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open AG Wall Worth Filter _root_.Topology ClockData.PeakWidth

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Mask S} (σ : Summit t Ω)

private lemma twice {R : Roster} (Q : Shape R) : Q.duo.dim = 2 * Q.dim := by
  change ∑ x : Bool × R.I, (Q.profile x.2).totalDim = _
  simp [Fintype.sum_prod_type,two_mul,Shape.dim]

lemma work_dim (t : EaglePath s) :
    t.air.shape.duo.dim = 2 * S.clock.totalDim := by rw [twice, t.dim]

variable [Vent]

abbrev hall (i : σ.F.I) : Dome (l.imprint σ.hΩ) t.fan := (σ.X i).dome

def desk (i) (G : (σ.hall i).Pic) (Φ : (σ.hall i).Fees) (δ : ℝ) : t.air.Desk (σ.hall i) where
  waves := σ.boothHoriz i
  smul r v := by
    unfold boothHoriz
    rw [map_smul, ← smul_neg, map_smul]
  G := G
  Φ := Φ
  δ := δ

abbrev till (i G) := σ.desk i G (σ.one i) 1

variable {σ} {i : σ.F.I} {G : EPicR (σ.X i).farm.special.gd}
  {d Φ : VDivR (σ.X i).farm.param}
  {a : Mask S} {z : S.clock.PeakWidth} {m q δ : ℝ}
  {w : t.air.shape.duo.Panel → ℝ} {n : ℕ}

lemma Covers.pays (c : σ.Covers i G z d m) (h : t.air.Restores w z) (Φ δ) :
    (σ.desk i G Φ δ).Covers m w (ap z) d := by
  unfold Airspace.Desk.Covers Dome.gradient
  change m • G - (σ.boothHoriz i _ + _ - _) ∈ _
  unfold boothHoriz
  rw [h]
  exact c

lemma Budget.trades (c : σ.Budget i G Φ a q)
    (hn : t.fan.P ≤ n) (pd : 0 < δ) {ζ} (pz : 0 < ζ) :
    (σ.desk i G Φ δ).Trades n (Ω ⊓ a)
      ((q + ζ) * t.air.shape.duo.dim.factorial) := by
  unfold Airspace.Desk.Trades
  rw [work_dim]
  exact c n hn δ pd ζ pz

lemma Budget.trades' (c : σ.Budget i G Φ a q)
    (hn : t.fan.P ≤ n) (pd : 0 < δ) {ε} (pe : 0 < ε) :
    (σ.desk i G Φ δ).Trades n (Ω ⊓ a)
      (q * t.air.shape.duo.dim.factorial + ε) := by
  have h : 0 < (t.air.shape.duo.dim.factorial : ℝ) := by positivity
  have u := c.trades hn pd (div_pos pe h)
  rwa [add_mul, div_mul_cancel₀ _ h.ne'] at u

lemma one_eq : σ.one i = t.air.flat (σ.hall i) 1 := by
  rw [one,Airspace.flat,one_div]
  rfl

variable [Roofs]

lemma Covers.asks (c : σ.Covers i G z d m) (h : t.air.Restores w z)
    (b : t.air.Bright (σ.hall i) n (ap z) d) :
    (σ.till i G).Ask n m w (ap z) d 0 := by
  refine (c.pays h _ _).ask b ?_
  change ∀ v, ∀ x ∈ (t.air.season n).here,
    1 ≤ (σ.hall i).survey (t.air.season n) v x (σ.one i)
  rw [one_eq]
  exact fun _ _ hx => (b.toCard.survey_flat _ _ hx).ge

lemma Budget.stocked (c : σ.Budget i G (σ.one i) a q)
    (hn : t.fan.P ≤ n) (cover : σ.Covers i G z d 1)
    (b : t.air.Bright (σ.hall i) n (ap z) d) :
    t.air.Stocked (σ.hall i) n (Ω ⊓ a) z d q where
  bright := b
  issues _ h _ pe := ⟨_,cover.asks h b,_,le_rfl,c.trades' hn one_pos pe⟩

variable [law : VentLaw]
include law

lemma Sound.beacon (h : σ.Sound) (hn : t.fan.P ≤ n) (i) :
    t.air.Beacon (σ.hall i) n := by
  have x := (σ.X i).excellent
  have y := h.valid.season hn
  exact ⟨⟨h.valid.air, x.stationary y⟩, _,_,x,y⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
