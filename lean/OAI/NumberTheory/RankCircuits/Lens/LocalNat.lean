/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Range
public import OAI.NumberTheory.RankCircuits.Lens.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {g G : Scale} {a c x : ℝˢ}

/-- A short discrete mean value inequality. -/
theorem Legal.nat_step {F : ℕˢ → G.R} (lf : Legal F) {n : ℕˢ}
    (p : 0 < n) (m : G.Mod n) :
    ∃ i : ℕˢ, i < n ∧ G.res n * (F (i+1) - F i) ≤ F n - F 0 := by
  obtain ⟨f,mf,w⟩ := lf.liftNat (n:=n) (by trop [G.below])
  have h : ∃ i : ℕˢ, i < n ∧ (n : ℝˢ) * (f (i+1) - f i) ≤ f n - f 0 := by
    standardize with p
    obtain ⟨i, hi, low⟩ := Finset.exists_min_image (Finset.range n)
      (fun i => f (i+1)-f i) ⟨0,Finset.mem_range.mpr p⟩
    refine ⟨i,Finset.mem_range.mp hi,?_⟩
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub] using Finset.sum_le_sum low
  obtain ⟨i, e, low⟩ := h
  refine ⟨i,e,?_⟩
  have k (j : ℕˢ) (l : j ≤ n) : F j = G.res (f j) := by rw [w,min_eq_left l]
  rw [k (i+1) (by standardize with e; omega),k i e.le,k n le_rfl,k 0 (by standardize; omega)]
  rw [← Scale.res_sub (mf _) (mf _), ← Scale.res_mul m ((mf _).sub (mf _)),
      ← Scale.res_sub (mf _) (mf _)]
  rtrop [mf (i+1),mf i,mf n,mf 0]

theorem telescope_nat {f : ℕˢ → G.R} (hG : g ≤ G)
    {n : ℕˢ} (m : g.Mod n)
    (step : ∀ i : ℕˢ, i < n → (f i).val + x ≤ₐ[g.v] (f (i+1)).val)
    (lf : Legal f := by legal) :
    (f 0).val + n*x ≤ₐ[g.v] (f n).val := by
  rcases eq_or_lt_of_le (show 0 ≤ n by standardize; exact n.zero_le) with rfl|p
  · rw [hnatCast_zero]; rtrop
  obtain ⟨i, e, low⟩ := lf.nat_step p (by trop)
  have s : x ≤ₐ[g.v] (f (i+1) - f i).val := by rtrop [step i e]
  have nn : (0 : ℝˢ) ≤ n := by standardize; positivity
  have s' : n*x ≤ₐ[g.v] (n : ℝˢ) * (f (i+1) - f i).val := by trop +ring [(n : ℝˢ)*(x - (f (i+1)-f i).val)]
  rtrop +ring [((n : ℝˢ) - (G.res n).val)*(f (i+1)-f i).val]

/-- Detecting a slope from linear envelopes by iteration. -/
theorem slope_upper {f : ℕˢ → G.R} (hG : g ≤ G)
    (cm : g.Mod c)
    (bound : ∀ n : ℕˢ, g.Mod n →
      (f n).val ≤ₐ[g.v] (f 0).val + n*a + c)
    (step : ∀ n : ℕˢ, g.Mod n →
      (f n).val + x ≤ₐ[g.v] (f (n+1)).val)
    (lf : Legal f := by legal) :
    x ≤ₐ[g.v] a := by
  by_contra bad
  let r := (|c|+1)/(x-a)
  have p : 0 ≤ r := by unfold r; trop
  have m : g.Mod r := by unfold r; trop
  obtain ⟨n, l, u⟩ : ∃ n : ℕˢ, r ≤ n ∧ (n : ℝˢ) < r + 1 := by
    standardize with p; exact ⟨_,Nat.le_ceil _,Nat.ceil_lt_add_one p⟩
  have nm : g.Mod n := by trop
  have h := telescope_nat hG nm (x:=x) (fun i hi => step i (by
    have : 0 ≤ (i : ℝˢ) ∧ (i : ℝˢ) ≤ n := by standardize with hi; exact_mod_cast And.intro i.zero_le hi.le
    trop)) lf
  have : 0 < x-a := by trop
  have : c+1 ≤ n*x - n*a := by cash
  trop [bound n nm]

theorem slope_lower {f : ℕˢ → G.R} (hG : g ≤ G)
    (cm : g.Mod c)
    (bound : ∀ n : ℕˢ, g.Mod n →
      (f 0).val + n*a - c ≤ₐ[g.v] (f n).val)
    (step : ∀ n : ℕˢ, g.Mod n →
      (f (n+1)).val ≤ₐ[g.v] (f n).val + x)
    (lf : Legal f := by legal) :
    a ≤ₐ[g.v] x := by
  suffices -x ≤ₐ[g.v] -a by trop
  apply slope_upper (f:=fun n => -f n) hG cm
  · intro n m; rw [mul_neg]; rtrop [bound n m]
  · intro n m; rtrop [step n m]

theorem slope_sandwich {f : ℕˢ → G.R} (hG : g ≤ G)
    {a b c d x : G.R} (cm : g.Mod c.val) (dm : g.Mod d.val)
    (zero : f 0 = 0)
    (bound : ∀ n : ℕˢ, g.Mod n →
      G.res n * a - c ≤ f n ∧ f n ≤ G.res n * b + d)
    (step : ∀ n : ℕˢ, g.Mod n → (f (n+1)).val =ₐ[g.v] (f n + x).val)
    (lf : Legal f := by legal) :
    a.val ≤ₐ[g.v] x.val ∧ x.val ≤ₐ[g.v] b.val := by
  constructor
  · apply slope_lower (f:=f) hG cm
    · intro n m; rtrop +ring [bound n m,((n : ℝˢ)-(G.res n).val)*a.val]
    · intro n m; rtrop [step n m]
  · apply slope_upper (f:=f) hG dm
    · intro n m; rtrop +ring [bound n m,((n : ℝˢ)-(G.res n).val)*b.val]
    · intro n m; rtrop [step n m]

end OAI.NumberTheory.RankCircuits.NSA
