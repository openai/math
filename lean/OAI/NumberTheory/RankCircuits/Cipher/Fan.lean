module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.NSA.Range
public import OAI.NumberTheory.RankCircuits.Cipher.Ribbon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Cipher
open NSA Growth ScaleSeq Igneous Square Harp Leaf Hearth Ramp Tunnel Arena.Pt
open scoped Rack

variable {g : Scale} {A : Arena g} {V : A.Obj}

/-- Cumulative mask rays. -/
structure Fan (cells : Mask → V.Pt) (R : ℕˢ → V.Pt) (shadow : V.Pt) (h : ℝˢ) : Prop where
  legal : Legal R
  zero : R 0 = 0
  step (i : Mask) : (R (hval i+1)).Near gS (R (hval i) + cells i)
  orth : (shadow.pair (R maskCount)).val =ₐ[gS.v] 0
  norm : (R maskCount).norm.val^2 =ₐ[gS.v] gain^2 * (breadth*h)

private theorem oneStep (f : ℕˢ ⟶ᵢ ℝˢ) {n : ℕˢ} (hn : 0 < n) :
    ∃ i : HFin n, n * (f (hval i+1) - f (hval i)) ≤ f n - f 0 := by
  standardize with hn
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image (Finset.range n) (fun j => f (j+1)-f j)
    (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩
  rw [← Finset.sum_range_sub]
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_range] using Finset.sum_le_sum h

theorem oneStep_res {a : ℝˢ} (ha : g.Mod a) (f : ℕˢ → g.R)
    {n : ℕˢ} (hn : 0 < n) (mn : (n : ℝˢ) ≼ₐ[a] 1)
    (tiny : (n : ℝˢ) ≼ₐ[horizonH] 1 := by trop)
    (lf : Legal f := by legal) :
    ∃ i : HFin n, n * ((f (hval i+1)).val - (f (hval i)).val)
      ≤ₐ[a] (f n).val - (f 0).val := by
  obtain ⟨v,hv⟩ := lf.approxNat tiny
  obtain ⟨i,h⟩ := oneStep v hn
  exact ⟨i, by
    xtrop [hv 0 (by standardize;omega),hv n le_rfl,
      hv (hval i) (by standardize;omega),hv (hval i+1) (by standardize;omega)]⟩

variable {cells : Mask → V.Pt} {R : ℕˢ → V.Pt} {shadow Y : V.Pt} {h q : ℝˢ}

theorem Fan.lower (gg : gS ≤ g) (fan : Fan cells R shadow h)
    (m : gS.Mod Y.norm.val)
    (hits : ∀ i, q ≤ₐ[gS.v] ((cells i).pair Y).val) :
    breadth * q ≤ₐ[gS.v] ((R maskCount).pair Y).val := by
  have := fan.legal
  obtain ⟨i,e⟩ := oneStep_res (a:=gS.v) (by rtrop) (fun k => (R k).pair Y) maskCount_pos (by rtrop)
  rw [fan.zero, zero_pair,maskCount_cast] at e
  have p := pair_superadd (R (hval i)) (cells i) Y
  xrtrop [hits i,(fan.step i).pair_one m]

private theorem collect (h0 : 0 ≤ h) (hh : h ≤ Q 498)
    {n d θ : ℝˢ} (hn : 0 ≤ n)
    (small : n^2 =ₐ[gS.v] gain^2 * (breadth*h))
    (tot : breadth * q ≤ₐ[gS.v] d * n)
    (θ₁ : 0 ≤ θ) (θ₂ : θ ≤ gain)
    (cost : d ≤ θ * hsqrt (breadth*h) + Q 498) :
    q ≤ₐ[Q 499] θ * gain * h := by
  let r := hsqrt (breadth*h)
  change d ≤ θ * r + Q 498 at cost
  have r2 : r ^ 2 = breadth*h := by xtrop only [h0] unfold [r]
  have r0 : 0 ≤ r := by xtrop only unfold [r]
  have sq : n =ₐ[gS.v] gain * r := by
    rw [← r2, ← mul_pow] at small
    xtrop only [r0,hn,small]
  have upd : breadth * q ≤ₐ[gS.v] (θ * r + Q 498) * (gain * r) := by
    xtrop only [cost,tot,sq,r2,θ₁,θ₂,h0,hh,hn]
  rw [add_mul,show θ * r * (gain * r) = breadth * (θ * gain * h) by
    rw [mul_mul_mul_comm,← pow_two,r2]; ring] at upd
  xtrop only [upd,r2,h0,hh,breadth * (q - θ * gain * h)]

theorem Fan.cap (gg : gS ≤ g) (fan : Fan cells R shadow h)
    (h0 : 0 ≤ h) (hh : h ≤ Q 498) {θ : ℝˢ} (θ₁ : 0 ≤ θ) (θ₂ : θ ≤ gain)
    (m : gS.Mod Y.norm.val)
    (cost : (Y.d shadow).val ≤ θ * hsqrt (breadth*h) + Q 498)
    (hits : ∀ i, q ≤ₐ[gS.v] ((cells i).pair Y).val) :
    q ≤ₐ[Q 499] θ * gain * h := by
  refine collect h0 hh (by rtrop only [(R maskCount).norm_nonneg]) fan.norm ?_ θ₁ θ₂ cost
  have l := fan.lower gg m hits
  rw [pair_comm] at l
  rtrop only [gg,l,fan.orth,abs_pair_sub Y shadow (R maskCount)]

end Cipher
end OAI.NumberTheory.RankCircuits
