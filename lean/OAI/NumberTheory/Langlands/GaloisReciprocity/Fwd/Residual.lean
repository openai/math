module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Price
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular

/-!
# Uniform residual cost bound

Use a very far left slot with mass close to width; its scalar cost tends
to zero. High slot specializes into it on a whole horizon sample,
even at fixed frequency shift of the high slot. The specialization bonus
then gives a lower bound on cost per unit rank, uniformly for all subcuts
of all integer translates of sufficiently thin high slots.

The uniformity here, including over different tapes with the same parameters,
will let us select sectors visualized by layers of a graded tape, even
though the rates of decay on the left may depend on the layer.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}

namespace Paid

variable {A : R.Bundle} {V W : A.Cut} {x y : ℝ}

theorem adjust (h : Paid A V x) (hn : A.Neutral) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ x ∧ A.d V = ↑(-z) ∧ A.Rational V := by
  have lo : ↑(-x) ≤ A.d V := by
    rw [EReal.coe_neg]
    exact EReal.neg_le.mp h
  have hi := hn.nonpos V
  have t : A.d V ≠ ⊤ := (hi.trans_lt (by simp)).ne
  have b : A.d V ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le lo).ne'
  have e := EReal.coe_toReal t b
  rw [← e] at lo hi
  norm_cast at lo hi
  refine ⟨-(A.d V).toReal, by linarith, by linarith, by rw [neg_neg, e], ?_⟩
  by_contra hn'
  exact b (le_bot_iff.mp (iSup_le fun S => iSup_le fun hs => (hn' ⟨S,hs⟩).elim))

theorem uncross (hx : Paid A V x) (hy : Paid A W y) (hn : A.Neutral) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ Paid A (V ⊔ W) c ∧ Paid A (V ⊓ W) d ∧ c + d ≤ x + y := by
  have lo : (↑(-(x+y)) : EReal) ≤ A.d (V ⊔ W) + A.d (V ⊓ W) := by
    refine le_trans ?_ (A.d_add_d_le V W)
    rw [neg_add, EReal.coe_add, EReal.coe_neg, EReal.coe_neg]
    exact add_le_add (EReal.neg_le.mp hx) (EReal.neg_le.mp hy)
  have pc : Paid A (V ⊔ W) (x+y) := by
    have hl := lo.trans (add_le_of_nonpos_right (hn.nonpos _))
    rw [EReal.coe_neg] at hl
    exact EReal.neg_le.mp hl
  have pd : Paid A (V ⊓ W) (x+y) := by
    have hl := lo.trans (add_le_of_nonpos_left (hn.nonpos _))
    rw [EReal.coe_neg] at hl
    exact EReal.neg_le.mp hl
  obtain ⟨c,hc,_,ec,_⟩ := pc.adjust hn
  obtain ⟨d,hd,_,ed,_⟩ := pd.adjust hn
  rw [ec, ed, ← EReal.coe_add] at lo
  norm_cast at lo
  exact ⟨c,d,hc,hd,by rw [Paid, ec]; simp,by rw [Paid, ed]; simp,by linarith⟩

theorem coverage [Arith.Excess R] (hx : Paid A V x) (hy : Paid A W y)
    (hn : A.Neutral) (hd : Disjoint V W) (hp : P.ValidOn U)
    (S : Finset Nat.Primes) (hS : ∀ p ∈ S, p ∈ U)
    (r : Nat.Primes → ℝ) (hr : ∀ p ∈ S, 0 < r p)
    (he : ∀ p ∈ S, P.sp p 0 (r p) A V ≤ P.sp p 0 (r p) A W) :
    (∑ p ∈ S, r p) * rk V ≤ x + y := by
  obtain ⟨c,_,hc,ec,vc⟩ := hx.adjust hn
  obtain ⟨d,_,hd',ed,wd⟩ := hy.adjust hn
  have pw : Pairwise (fun p q : S => (P.place p).Coprime (P.place q)) :=
    fun p q ne => hp.coprime (hS _ p.2) (hS _ q.2) (ne ∘ Subtype.ext)
  have : ∀ p : S, (P.spec p).Good := fun p => hp.spec (hS _ p.2)
  have k := Arith.sum_weight_mul_excess_le pw (fun p => P.spec p)
    S.attach (fun _ => 0) (fun p => r p) vc wd
  rw [Finset.sum_mul, ← Finset.sum_attach]
  refine le_trans (Eq.le ?_) (k.trans ?_)
  · refine Finset.sum_congr rfl fun p _ => ?_
    have le : (P.spec p).sp 0 (r p) A V ≤ (P.spec p).sp 0 (r p) A W := he _ p.2
    have b : R.rank (⊥ : A.Cut).obj = 0 := Sb.rk_bot A.gen
    rw [Arith.Specialization.excess, hd.eq_bot, b, mul_zero, sub_zero,
      inf_eq_left.mpr le, Arith.Place.len, mul_div_cancel₀ _ (P.place p).weight_pos.ne',
      ← Arith.rk_sb, Arith.Specialization.rk_sp, Arith.width, sub_zero,
      max_eq_left (hr _ p.2).le, hp.weight (hS _ p.2), one_mul]
  · rw [ec, ed, EReal.toReal_coe, EReal.toReal_coe]
    linarith [EReal.toReal_nonpos (hn.nonpos (V ⊔ W)), EReal.toReal_nonpos (hn.nonpos (V ⊓ W))]

end Paid

namespace SlotScalar

def Fades (t : SlotScalar R L) : Prop :=
  ∀ {B : Box L}, RatBox B → B.mass < t.width → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℤ in atTop, Paid t.base (t.slot (B.shift (-(n : ℝ)))) ε

theorem lower [Arith.Excess R] (hp : P.ValidOn U) (hu : Horizon U)
    {t : SlotScalar R L} (v : t.Valid P U) (hf : t.Fades)
    {B C : Box L} (hc : RatBox C) (hm : B.mass + C.mass ≤ t.width)
    (ha : B.age < C.age) (hl : B.band.len < C.band.len)
    {V x} (hv : V ≤ t.slot B) (hx : Paid t.base V x) :
    ((C.age-B.age)*(C.band.len-B.band.len)) * B.band.lower * rk V ≤ x := by
  let a := B.band.hi - C.band.hi
  let b := B.band.lo - C.band.lo
  have hab : C.band.len - B.band.len = b-a := by unfold a b FBand.len; ring
  let d := (C.age-B.age) * B.band.lower
  have dp : 0 < d := mul_pos (sub_pos.mpr ha) (Real.exp_pos _)
  rw [hab, mul_right_comm _ (b-a)]
  change d * (b-a) * rk V ≤ _
  let k := ((hu a b (by linarith)).const_mul d).mul_const (rk V)
  have hc' : C.mass < t.width := by linarith [B.mass_pos]
  refine le_of_forall_pos_le_add fun ε he => le_of_tendsto k ?_
  filter_upwards [hf hc hc' ε he, tendsto_intCast_atTop_atTop.eventually
    (eventually_ge_atTop (C.band.hi - B.band.lo))] with n hn hnc
  let D := C.shift (-(n : ℝ))
  have had : Apart D B := Apart.of_le (by
    change C.band.hi + - ↑n ≤ B.band.lo
    linarith)
  have hd : D.mass = C.mass := mass_shift ..
  have dis := (v.apart_disjoint had.symm (by rwa [hd])).mono_left hv
  rw [Finset.mul_sum]
  have pos (p) := mul_pos dp (weightP_pos p)
  refine hx.coverage hn v.neutral dis hp _
    (fun _ hi => ((mem_primesIn ..).mp hi).1)
    (fun p => d * weightP p) (fun p _ => pos p) ?_
  intro p hi
  obtain ⟨pu,h₁,h₂⟩ := (mem_primesIn ..).mp hi
  have := hp.spec pu
  have lens : Lens p (-1) B D (d * weightP p) := by
    refine ⟨?_,ha,pos p,?_⟩
    · simp only [shifted, D, Box.shift_band, FBand.le_iff, FBand.shift_lo, FBand.shift_hi,
        Int.cast_neg, Int.cast_one, neg_one_mul]
      unfold a at h₁; unfold b at h₂
      constructor <;> linarith only [h₁,h₂]
    · rw [aperture_back]; exact le_rfl
  exact (((P.spec p).spMono _ _ _).monotone hv).trans
    (v.lens pu (by decide) (by linarith [C.mass_pos]) (hd.trans_le hc'.le) lens)

end SlotScalar

namespace Probe

variable {q : Probe L} {d ε : ℝ}

/-- Witnesses that the kth high probe is thin enough for a uniform residual bound. -/
def Thin (q : Probe L) (d ε : ℝ) (k : ℕ) : Prop :=
  ∃ C : Box L, RatBox C ∧
    (q.ref k).mass + C.mass ≤ d ∧
    (q.ref k).age < C.age ∧
    (q.ref k).band.len < C.band.len ∧
    d - ε ≤ (C.age - (q.ref k).age) * (C.band.len - (q.ref k).band.len)

theorem Valid.eventually_thin (v : q.Valid) (hL : 0 < L) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ k in q.outer, q.Thin d ε k := by
  obtain ⟨C,hc,hx,hc'⟩ := exists_ratBox_lt hL hd (sub_lt_self d he)
  have lim : Tendsto (fun k => (C.age - (q.ref k).age) * (C.band.len - (q.ref k).band.len))
      q.outer (𝓝 C.mass) := by
    simpa only [sub_zero, Box.mass] using
      (v.thin.const_sub C.age).mul (v.narrow.const_sub C.band.len)
  filter_upwards [v.thin.eventually (gt_mem_nhds C.pos),
    v.narrow.eventually (gt_mem_nhds C.band.len_pos), lim.eventually (le_mem_nhds hx),
    v.ref_mass.eventually (ge_mem_nhds (sub_pos.mpr hc'))] with i ha hl hk hm
  exact ⟨C,hc,le_sub_iff_add_le.mp hm,ha,hl,hk⟩

theorem Thin.fit {i : Index} (h : q.Thin d ε i.1) : (q.high i).mass < d := by
  obtain ⟨C,_,hm,_⟩ := h
  rw [mass_eq]
  linarith [C.mass_pos]

theorem Thin.lower [Arith.Excess R] (hp : P.ValidOn U) (hu : Horizon U)
    {t : SlotScalar R L} (v : t.Valid P U) (hf : t.Fades)
    (hq : q.Valid) {i : Index} (h : q.Thin t.width ε i.1)
    {V x} (hv : V ≤ t.slot (q.high i)) (hx : Paid t.base V x) :
    (t.width - ε) * scale i * rk V ≤ x := by
  obtain ⟨C,hc,hm,ha,hl,hc'⟩ := h
  have ae : (q.high i).age = (q.ref i.1).age := rfl
  have le : (q.high i).band.len = (q.ref i.1).band.len := by simp [high]
  refine le_trans ?_ (SlotScalar.lower hp hu v hf (B := q.high i) hc
    (by rwa [mass_eq]) ha (by rwa [le]) hv hx)
  rw [hq.lower_high, ae, le]
  have vp : 0 ≤ rk V := (Sb.rk_bot _).symm.le.trans (rk_mono bot_le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (scale_pos i).le) vp

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
