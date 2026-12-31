module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Test
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Matched bands and pitch geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Filter Topology Set

variable {L : ℝ}

namespace Cadence

variable {p : Nat.Primes} {A B : Box L} {j : ℤ}

def Closed (A : Box L) : Set ℝ := Icc A.band.lo A.band.hi

/-- Narrow the bands as needed, retaining full duration proportional to
the smaller log-frequency-scale factor. Age ratio fixed at 2. -/
theorem bands (hL : 0 < L) (p : Nat.Primes) (j : ℤ)
    {x y k} (pos : 0 < k) (eq : y = x + j * logPrime p)
    {U V} (u : U ∈ 𝓝 x) (v : V ∈ 𝓝 y) :
    ∃ A B : Box L,
      Closed A ⊆ U ∧ Closed B ⊆ V ∧ A.age = 2 * k ∧ B.age = k ∧
      A.mass = 2 * B.mass ∧
      ∀ d, 0 ≤ d → d ≤ k * logPrime p * min (Real.exp x) (Real.exp y) →
      Cross p j A B (-d) 0 := by
  subst y
  let s : ℝ := j * logPrime p
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem u (((continuous_id.add (continuous_const (y := s))).tendsto x) v))
  let I : FBand L :=
    ⟨x,x + min L (ε/2),lt_add_of_pos_right _ (lt_min hL (half_pos hε)),
      by rw [add_sub_cancel_left]; exact min_le_left ..⟩
  have sub : Icc I.lo I.hi ⊆ U ∩ (· + s) ⁻¹' V := by
    rintro a ⟨l,r⟩
    change x ≤ a at l
    change a ≤ x + min L (ε/2) at r
    apply h
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
    linarith [min_le_right L (ε/2)]
  refine ⟨⟨I,2*k,by positivity⟩,⟨I.shift s,k,pos⟩,sub.trans inter_subset_left,
    ?_,rfl,rfl,?_,fun d hd le => ⟨rfl,?_,neg_nonpos.mpr hd,?_⟩⟩
  · rintro a ⟨l,r⟩
    rw [← sub_add_cancel a s]
    exact (sub (show a-s ∈ Icc I.lo I.hi from
      ⟨le_sub_iff_add_le.mpr l,sub_le_iff_le_add.mpr r⟩)).2
  · simp only [Box.mass,FBand.shift_len,mul_assoc]
  · exact show k < 2*k by linarith
  · simp only [crossDepth,zero_sub,neg_neg,show 2*k-k = k by ring]
    exact le

variable {G : Type} [Group G] {z z' : TimeGroup G}

theorem label (short : L < logPrime p)
    (band : B.band = A.band.shift (j * logPrime p))
    (lo : z.1.toAdd ∈ Closed A) (hi : z'.1.toAdd ∈ Closed B)
    {g} (mem : z⁻¹ * z' ∈ Subgroup.zpowers (pitch p g)) :
    z'.2 = z.2 * g ^ j := by
  obtain ⟨k,hk⟩ := mem
  have time := congrArg (fun x : TimeGroup G => x.1.toAdd) hk
  simp [pitch, zsmul_eq_mul] at time
  have diff : |(k:ℝ)-j| < 1 := by
    rw [Closed, band, FBand.shift_lo, FBand.shift_hi] at hi
    rw [← mul_lt_mul_iff_of_pos_right (logPrime_pos p),
      one_mul]
    conv_lhs => rw [← abs_of_pos (logPrime_pos p)]
    rw [← abs_mul,abs_lt]
    constructor <;> linarith [A.band.short,lo.1,lo.2,hi.1,hi.2]
  have : |k-j| < 1 := by exact_mod_cast diff
  rw [abs_lt] at this
  have kj : k = j := by omega
  subst k
  exact congrArg Prod.snd (show z' = z * pitch p g ^ j by
    dsimp only at hk
    rw [hk,mul_inv_cancel_left])

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    {s : Set G} (A : Box L)

omit [Group G]
open Classical in
theorem trace (hs : MeasurableSet s) (hz : z ∈ tsupport (A.bar hs)) :
    z.1.toAdd ∈ Closed A ∧ z.2 ∈ closure s := by
  refine closure_minimal (t := {z : TimeGroup G | z.1.toAdd ∈ Closed A} ∩
      {z : TimeGroup G | z.2 ∈ closure s}) ?_
    ((isClosed_Icc.preimage ?_).inter (isClosed_closure.preimage continuous_snd)) hz
  · intro y hy
    rw [Function.mem_support,Box.bar_apply] at hy
    split at hy
    next h => exact ⟨⟨h.1.1.le,h.1.2⟩,subset_closure h.2⟩
    · contradiction
  · exact continuous_fst

theorem sub_bar (hs : MeasurableSet s) :
    A.profile - A.bar hs.compl = A.bar hs := by
  classical
  ext y
  by_cases h : y.2 ∈ s <;> simp [Box.profile, Profile.sub_apply, Box.bar_apply,h]
  split; exact A.pos.le; exact le_rfl

end Cadence
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
