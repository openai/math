/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import OAI.NumberTheory.RankCircuits.Cash.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {g G : Scale} {a b : ℝˢ}

/-- Telescoping legal interval inequalities through precision g.

To show an inequality on a ≤ b through g (f ≤ 0), show the discrepancy f is
subadditive under concatenation and with arbitrarily small local slope. -/
theorem telescope_interval {f : ℝˢ → ℝˢ → G.R} (hG : g ≤ G) (hab : a ≤ b) (hb : g.Mod (b-a))
    (add : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b →
      (f a y).val ≤ₐ[g.v] (f a x).val + (f x y).val)
    (small : ∀ ε : ℝˢ, 0 < ε → ε ≤ 1 → g.Mod ε⁻¹ →
      ∃ δ : ℝˢ, 0 < δ ∧ δ ≤ 1 ∧ g.Mod δ⁻¹ ∧
        ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b → y - x ≤ δ →
          (f x y).val ≤ₐ[g.v] ε * δ)
    (lf : Legal (f a) := by legal) :
    (f a b).val ≤ₐ[g.v] 0 := by
  by_contra bad
  have pos : 0 < (f a b).val := by trop
  let ε := min 1 ((f a b).val / (4 + 2*(b-a)))
  have p : 0 < ε := by unfold ε; cash
  have q : ε ≤ 1 := min_le_left _ _
  have eq : 4*ε + 2*ε*(b-a) ≤ (f a b).val := by unfold ε; cash
  have em : g.Mod ε⁻¹ := by unfold ε; trop
  obtain ⟨δ,d0,d1,dm,hsmall⟩ := small ε p q em

  obtain ⟨n,t,bounds,endpt,step,lim⟩ : ∃ n : ℕˢ, ∃ t : HFin n ⟶ᵢ fixed ℝ,
      (∀ i, a ≤ t i ∧ t i ≤ b) ∧ (∃ i, t i = b) ∧
      (∀ i, ¬ t i - a ≤ δ → ∃ j, t j = t i - δ) ∧
      (n:ℝˢ) ≤ (b-a)/δ + 1 := by
    standardize with hab d0
    have p : 0 ≤ (b-a)/δ := div_nonneg (sub_nonneg.mpr hab) d0.le
    refine ⟨⌊(b-a)/δ⌋₊+1, fun i => b - i.val * δ, ?_, ⟨0,by simp⟩, ?_, ?_⟩
    · intro i
      have := (Nat.le_floor_iff p).mp (Nat.lt_succ_iff.mp i.isLt)
      rw [le_div_iff₀ d0] at this
      exact ⟨by linarith, sub_le_self _ (by positivity)⟩
    · intro i h
      have s : i.val + 1 ≤ ⌊(b-a)/δ⌋₊ := by
        rw [Nat.le_floor_iff p, le_div_iff₀ d0]
        push_cast; linarith
      refine ⟨⟨i.val+1, Nat.lt_succ_of_le s⟩, ?_⟩
      dsimp; push_cast; ring
    · push_cast; linarith [Nat.floor_le p]
  have np : 0 ≤ (n:ℝˢ) := by standardize; positivity
  have : Nonempty (HFin n) := ⟨endpt.choose⟩
  have : G.Small (HFin n) := Scale.small_hFin (by trop)
  have l : Legal (fun x => f a (t x) - G.res (2*ε*(t x-a))) := by
    have m (x) : G.Mod (2*ε*(t x-a)) := by trop [bounds x]
    change Legal (fun x => f a (t x) - G.res' _ (m x))
    legal
  obtain ⟨z,hz⟩ := l.exists_max
  let y := t z
  obtain ⟨ya,yb⟩ := bounds z
  have maxe (x : ℝˢ) (xt : ∃ i, t i = x) :
      (f a x).val - 2*ε*(x-a) ≤ₐ[g.v] (f a y).val - 2*ε*(y-a) := by
    obtain ⟨i,e⟩ := xt
    obtain ⟨ax,xb⟩ : a ≤ x ∧ x ≤ b := e ▸ bounds i
    specialize hz i
    rw [e] at hz
    dsimp [y]
    rtrop

  change a ≤ y at ya; change y ≤ b at yb
  by_cases near : y-a ≤ δ
  · have ed : ε * δ ≤ ε := by cash only [d1,p]
    trop [maxe b endpt,hsmall a y le_rfl ya yb near]
  · have en : y - (y - δ) ≤ δ := by cash only
    have ax : a ≤ y - δ := by cash only [near]
    have xy : y - δ ≤ y := by cash only [d0]
    trop +ring [maxe (y - δ) (step z near),hsmall _ _ ax xy yb en,add _ _ ax xy yb]


theorem telescope_quadratic {f : ℝˢ → ℝˢ → G.R} (hG : g ≤ G) (hab : a ≤ b) (hb : g.Mod (b-a))
    (C : ℝˢ) (c : g.Mod C)
    (add : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b →
      (f a y).val ≤ₐ[g.v] (f a x).val + (f x y).val)
    (small : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b →
      (f x y).val ≤ₐ[g.v] C * (y-x)^2)
    (lf : Legal (f a) := by legal) :
    (f a b).val ≤ₐ[g.v] 0 := by
  apply telescope_interval hG hab hb add
  intro ε p q em
  let δ := ε/(|C|+1)
  have d0 : 0 < δ := by unfold δ; cash
  have d1 : δ ≤ 1 := by unfold δ; cash
  refine ⟨δ,d0,d1,by unfold δ; trop,?_⟩
  intro x y h1 h2 h3 h4
  have cost : C*(y-x) ≤ ε := by cash [C*δ, |C| * δ]
  have : C * (y-x)^2 ≤ ε * δ := by cash -zeta
  trop only [small x y h1 h2 h3,this]


theorem telescope_chunk {f : ℝˢ → ℝˢ → G.R} (hG : g ≤ G) (hab : a ≤ b) (hb : g.Mod (b-a))
    {d : ℝˢ} (d0 : 0 < d) (dm : g.Mod d⁻¹)
    (add : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b →
      (f a y).val ≤ₐ[g.v] (f a x).val + (f x y).val)
    (small : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b → y-x ≤ d →
      (f x y).val ≤ₐ[g.v] 0)
    (lf : Legal (f a) := by legal) :
    (f a b).val ≤ₐ[g.v] 0 := by
  apply telescope_interval hG hab hb add
  intro ε p _ _
  refine ⟨min d 1,by trop,min_le_right ..,by trop,?_⟩
  intro x y h1 h2 h3 h4
  trop [small x y h1 h2 h3 (le_trans h4 (min_le_left ..))]

end OAI.NumberTheory.RankCircuits.NSA
