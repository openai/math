module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore
public import OAI.NumberTheory.RankCircuits.ScaleSeq
public import OAI.NumberTheory.RankCircuits.Lens.PrimeInterval

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

@[trop_unfold] abbrev packetMax := Q 10000003
@[trop_unfold] abbrev packetLog := hlog packetMax

def packet : HFinset hPrimes :=
  ★[x := packetMax](PNT.primesOC (Real.log (Real.sqrt x)) (Real.log x))

/-- Prefer this for trop. -/
@[trop_unfold] def InPacket (p : HPrime) : Prop :=
  (hsqrt packetMax < p.num ∧ p.num ≤ packetMax) ∧
  packetLog / 2 ≤ p.log ∧ p.log ≤ packetLog

lemma mem_packet (p : HPrime) :
    p ∈ packet ↔ hsqrt packetMax < p.num ∧ p.num ≤ packetMax := by
  have hp := p.num_pos
  have hx : 0 < packetMax := by trop
  unfold packet
  standardize with hx hp
  rw [PNT.mem_primesOC]
  unfold PNT.logp
  rw [Real.log_lt_log_iff (by positivity) hp, Real.log_le_log_iff hp hx]

lemma inPacket (p : HPrime) (h : p ∈ packet) : InPacket p := by
  rw [mem_packet] at h
  refine ⟨h,?_⟩
  unfold packetLog
  have hx : 0 < packetMax := by trop
  standardize with hx h
  push_cast
  exact ⟨by rw [← Real.log_sqrt hx.le]; exact Real.log_le_log (by positivity) h.1.le,
    Real.log_le_log (lt_trans (by positivity) h.1) h.2⟩


structure Pool (S : HFinset hPrimes) : Prop where
  subset : S ⊆ packet
  misses : (HFinset.card (packet \ S) : ℝˢ) ≼ₐ[Q 10000001] 1

lemma pool_packet : Pool packet := by
  have h : (HFinset.card (packet \ packet) : ℝˢ) = 0 := by standardize; simp
  exact ⟨fun _ => id, by rw [h]; trop only⟩

namespace Pool

variable {S T : HFinset hPrimes}

lemma inPacket (h : Pool S) {p} (hp : p ∈ S) : InPacket p :=
  Pas.inPacket _ (h.subset hp)

lemma erase (h : Pool S) (k : (HFinset.card T : ℝˢ) ≼ₐ[Q 10000001] 1) :
    Pool (S \ T) := by
  refine ⟨fun _ hp => h.subset (HFinset.mem_sdiff.mp hp).1, ?_⟩
  have e : (HFinset.card (packet \ (S \ T)) : ℝˢ) ≤
      HFinset.card (packet \ S) + (HFinset.card T : ℝˢ) := by
    standardize
    norm_cast
    exact (Finset.card_le_card (by intro p; simp; tauto)).trans (Finset.card_union_le ..)
  have n : 0 ≤ (HFinset.card (packet \ (S \ T)) : ℝˢ) := by standardize; positivity
  trop only [e,n,k,h.misses]

lemma inter (h : Pool S) (k : Pool T) : Pool (S ∩ T) := by
  have g := h.subset
  have eq : S ∩ T = S \ (packet \ T) := by
    standardize with g
    ext p; simp; specialize g (i:=p); tauto
  rw [eq]
  exact h.erase k.misses


@[internal] private def prefixMass (S : HFinset hPrimes) (x : ℝˢ) : ℝˢ :=
  ★(∑ p ∈ S, if (p.val : ℝ) ≤ x then PNT.logp p / p.val else 0)

private lemma prefix_nonneg (S : HFinset hPrimes) (x : ℝˢ) : 0 ≤ prefixMass S x := by
  standardize
  refine Finset.sum_nonneg fun p _ => ?_
  split
  · have := PNT.logp_pos p; positivity
  · exact le_rfl

@[internal] private def piece (S : HFinset hPrimes) (x y : ℝˢ) : HFinset hPrimes :=
  ★(S.filter fun p => x < (p.val : ℝ) ∧ (p.val : ℝ) ≤ y)

@[internal] private def asSet (S : HFinset hPrimes) : PNT.PrimeSet := ★(S)
private lemma gain (S : HFinset hPrimes) (x y : ℝˢ) (hy : 0 < y) (hxy : x ≤ y) :
    PNT.logTotal (asSet (piece S x y)) / y ≤ prefixMass S y - prefixMass S x := by
  standardize with hy hxy
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← div_eq_mul_inv]
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  have k := PNT.logp_pos p
  rcases le_or_gt (p.val : ℝ) x with h|h
  · simp [h,h.trans hxy,not_lt.mpr h]
  rcases le_or_gt (p.val : ℝ) y with l|l
  · simp [h,not_le.mpr h,l]
    gcongr
  · simp [not_le.mpr h,not_le.mpr l]


private lemma step (h : Pool S) (pnt : PNT.Effective)
    (x : ℝˢ) (l : hsqrt packetMax ≤ x) (r : x*2 ≤ packetMax) :
    prefixMass S x + 1/3 ≤ prefixMass S (x*2) := by
  let y := x*2
  let B := packet \ S
  have gap (p : HPrime) (lp : x < p.num) (rp : p.num ≤ y) : p ∈ packet :=
    (mem_packet p).mpr ⟨l.trans_lt lp,rp.trans r⟩
  have t := pnt.logTotal_ge (N:=x) (by trop) (by trop) (x:=x) (by trop)
    (y:=y) (by unfold y; trop)
    (asSet (piece S x y)) (asSet B) (by
      have sm : (HFinset.card (packet \ S) : ℝˢ) ≼ hsqrt x := by trop only [l,h.misses]
      convert sm using 1
      unfold B; standardize; rfl) (by
      unfold B; standardize with gap
      intro p l r n
      let : DecidableEq Nat.Primes := fun a b => Classical.propDecidable _
      rw [Finset.mem_sdiff] at n
      exact Finset.mem_filter.mpr ⟨not_not.mp (fun a => n ⟨gap p l r,a⟩),l,r⟩)
  have b : 1/3 ≤ PNT.logTotal (asSet (piece S x y)) / y := by
    rw [le_div_iff₀ (by unfold y; trop)]
    apply le_trans _ t
    unfold y; trop
  exact le_sub_iff_add_le'.mp (b.trans (gain S _ _ (by unfold y; trop) (by unfold y; trop)))


private lemma descent (N : ℝ) (hn : 0 < N) (F : ℝ → ℝ) (h : ∀ x, 0 ≤ F x)
    (k : ∀ x, Real.sqrt N ≤ x → x*2 ≤ N → F x + 1/3 ≤ F (x*2)) :
    Real.log N / 2 ≤ 3 * F N + 1 := by
  suffices ∀ n : ℕ, ∀ x : ℝ, 0 < x → x ≤ N → F x * 3 < n →
      Real.log x ≤ Real.log N / 2 + (3*F x+1) by
    obtain ⟨n,e⟩ := exists_nat_gt (F N * 3)
    linarith only [this n N hn le_rfl e]
  intro n
  induction n with
  | zero => intro x _ _ t; norm_num at t; linarith [h x]
  | succ n ih =>
    intro x pos l t
    push_cast at t
    have a := Real.log_div pos.ne' (by norm_num : (2:ℝ) ≠ 0)
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rcases le_total (x/2) (Real.sqrt N) with g|g
    · have e := Real.log_le_log (by positivity) g
      rw [Real.log_sqrt hn.le] at e; linarith [h x]
    have m := k _ g (by linarith)
    rw [div_mul_cancel₀ _ (by norm_num)] at m
    linarith [ih (x/2) (by positivity) (by linarith) (by linarith)]


theorem log_mass (h : Pool S) (pnt : PNT.Effective) :
    packetLog / 8 ≤ hsumOn S (fun p : HPrime => p.log / p.num) := by
  have b := h.step pnt
  have n := prefix_nonneg S
  have hp : 0 < packetMax := by trop
  have g : packetLog / 2 ≤ 3 * prefixMass S packetMax + 1 := by
    unfold packetLog
    standardize with hp b n
    push_cast at *
    exact descent _ hp _ n b
  have high (p : HPrime) (hp : p ∈ S) : p.num ≤ packetMax := (h.inPacket hp).1.2
  have e : hsumOn S (fun p : HPrime => p.log / p.num) = prefixMass S packetMax := by
    standardize with high
    rw [FMeasure.eval_count]
    exact Finset.sum_congr rfl fun p hp => (ite_eq_left (high p hp)).symm
  trop only [g,e]

end Pool
end OAI.NumberTheory.RankCircuits.Pas
