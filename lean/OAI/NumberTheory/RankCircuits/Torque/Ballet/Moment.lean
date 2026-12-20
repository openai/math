/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Plane

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


open Velo MeasureTheory Filter
open scoped Topology

section
variable {X : Type*} [MeasurableSpace X]

/-- Integrable with a budget. -/
structure Funds (μ : Measure X) (f : X → ℝ) (a : ℝ) : Prop where
  integrable : Integrable f μ
  bound : (∫ x, f x ∂μ) ≤ a

namespace Funds

variable {μ : Measure X} {f g : X → ℝ} {a b : ℝ}

lemma of_mean (m : HasMean μ f a) : Funds μ f a := ⟨m.integrable,m.val.le⟩

lemma const [IsProbabilityMeasure μ] (a) : Funds μ (fun _ => a) a :=
  ⟨integrable_const _, by simp⟩

lemma mono (h : Funds μ f a) (le : a ≤ b) : Funds μ f b :=
  ⟨h.integrable,h.bound.trans le⟩

lemma add (h : Funds μ f a) (k : Funds μ g b) :
    Funds μ (fun x => f x + g x) (a+b) :=
  ⟨h.integrable.add k.integrable, by
    rw [integral_add h.integrable k.integrable]; exact add_le_add h.bound k.bound⟩

lemma scale (h : Funds μ f a) (c : 0 ≤ b) :
    Funds μ (fun x => b * f x) (b*a) :=
  ⟨h.integrable.const_mul b, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.bound c⟩


lemma pay (h : Funds μ f a) (m : HasMean μ g b) (le : ∀ x, g x ≤ f x) : b ≤ a :=
  m.val.ge.trans ((integral_mono m.integrable h.integrable le).trans h.bound)

lemma down (h : Funds μ f a) (mg : Measurable g) (nn : ∀ x, 0 ≤ g x)
    (le : ∀ x, g x ≤ f x) : Funds μ g a :=
  let i := h.integrable.mono' mg.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (nn x)]; exact le _)
  ⟨i,(integral_mono i h.integrable le).trans h.bound⟩

lemma series {f : ℕ → X → ℝ} {c : ℕ → ℝ}
    (m : ∀ i, Measurable (f i)) (nn : ∀ i x, 0 ≤ f i x)
    (fund : ∀ i, Funds μ (f i) (c i)) (sum : ∀ x, Summable (fun i => f i x))
    (cost : Summable c) :
    Funds μ (fun x => ∑' i, f i x) (∑' i, c i) := by
  let b i := ∫ x, f i x ∂μ
  have sb : Summable b :=
    cost.of_nonneg_of_le (fun i => integral_nonneg (nn i)) (fun i => (fund i).bound)
  have each i := (fund i).integrable
  have mean n : HasMean μ (fun x => ∑ i ∈ Finset.range n, f i x)
      (∑ i ∈ Finset.range n, b i) :=
    ⟨integrable_finsetSum _ (fun i _ => each i), integral_finsetSum _ (fun i _ => each i)⟩

  refine (Funds.of_mean (HasMean.monotone_limit mean
    (fun n x => Finset.sum_nonneg (fun i _ => nn i x)) ?_
    (Measurable.tsum m) (fun x => (sum x).hasSum.tendsto_sum_nat)
    sb.hasSum.tendsto_sum_nat)).mono (sb.tsum_le_tsum (fun i => (fund i).bound) cost)
  exact monotone_nat_of_le_succ fun n x =>
    by rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (nn n x)

end Funds
end


namespace Fit
variable (hp : Fit p z K)
include hp

lemma speed_fund : Funds hp.plane.law (fun v => v.1 ^ 2) (K^2) := by
  refine (Funds.of_mean (hp.plane.square PL.first)).mono ?_
  obtain ⟨A,a,b,h⟩ := hp.base_D
  have e := hp.plane.render_dir 1 0
  simp only [one_mul,zero_mul,add_zero] at e
  rw [e, ← hp.plane.flat.base]
  simpa [show hp.plane.base = hp.baseLine from rfl,h]
    using (show A ^ 2 ≤ K ^ 2 by gcongr)

lemma signed_fund {c s} (pos : 0 < c) (sign : IsSign s) :
    Funds hp.plane.law (fun v => hinge (s*v.1-c)) ((K/(1+c)^2)^2) := by
  have x := hp.draw_line (HasSt.of_std s)
  have tail := (hp.angle.tail s c sign pos).1
  rw [hp.Y_zero] at tail
  have m := hp.plane.mean_hinge (x.pl.add (PL.const (-(q.δ d*c)))) (PL.const 0)
  rw [Plane.render_shift _ x.pl,Plane.render_zero] at m
  simp only [sub_zero] at m
  have st := x.seen.tail hp.see_zero (-(q.δ d*c))
  have cap : D (shift (hp.plane.render (fun v => q.δ d*s*v.1)) (-(q.δ d*c)) ⊔ 0) 0
      ≤ (q.δ d*(K/(1+c)^2))^2 := by
    apply Capped.back _ st
    rw [Capped, EmbedStd.pow]
    xtrop only [tail]

  convert ((Funds.of_mean m).mono cap).scale (sq_nonneg (q.δ d)⁻¹) using 1
  · funext v
    rw [hinge, hinge,← mul_pow,mul_max_of_nonneg _ _ (inv_nonneg.mpr (q.δ_pos d).le),mul_zero]
    congr 2
    field_simp [(q.δ_pos d).ne']
    rw [sub_eq_add_neg]
  · rw [← mul_pow,inv_mul_cancel_left₀ (q.δ_pos d).ne']

lemma hinge_fund {c} (pos : 0 < c) :
    Funds hp.plane.law (fun v => hinge (|v.1|-c)) (2*(K/(1+c)^2)^2) := by
  rw [two_mul]
  refine ((hp.signed_fund pos (Or.inl rfl)).add (hp.signed_fund pos (Or.inr rfl))).down
    (by unfold hinge; fun_prop) (fun _ => sq_nonneg _) (fun v => ?_)
  rw [one_mul,neg_one_mul]
  rcases abs_cases v.1 with h|h <;> rw [h.1]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

end Fit

namespace Kurt

def piece (n : ℕ) (v : Phase) := (n+1:ℝ)^2 * hinge (|v.1|-(n+1))

lemma nn (n v) : 0 ≤ piece n v := by unfold piece hinge; positivity


lemma sum (v) : Summable (fun n => piece n v) := by
  obtain ⟨n,h⟩ := exists_nat_gt |v.1|
  refine summable_of_ne_finset_zero (s:=Finset.range n) (fun k hk => ?_)
  have l : (n:ℝ) ≤ k := by exact_mod_cast le_of_not_gt (mt Finset.mem_range.mpr hk)
  rw [piece,hinge,max_eq_right (by linarith)]
  simp

lemma majorant (v) : (1+v.1^2)^2 ≤ 1024*(1+∑' n, piece n v) := by
  have pos : 0 ≤ ∑' n, piece n v := tsum_nonneg fun n => nn n v
  rw [← sq_abs v.1]
  by_cases l : |v.1| ≤ 4
  · calc
      _ ≤ (1+(4:ℝ)^2)^2 := by gcongr
      _ ≤ _ := by linarith
  push Not at l
  let n := ⌊|v.1|/2⌋₊
  have a : (n:ℝ) ≤ |v.1|/2 := Nat.floor_le (by positivity)
  have b : |v.1|/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have c := (sum v).le_tsum n (fun i _ => nn i v)
  rw [piece,hinge] at c
  have d : (|v.1|/2)^2 * (|v.1|/4)^2 ≤ ∑' n, piece n v :=
    le_trans (by gcongr; cash) c
  nlinarith [sq_nonneg (|v.1|^2-1)]


def diff (n : ℕ) := 1 / (n+1:ℝ) - 1 / ((n+1:ℝ)+1)

lemma diff_sum : Summable diff := by
  refine summable_of_sum_range_le (c:=1)
    (fun n => by rw [diff]; apply sub_nonneg.mpr; gcongr; linarith) (fun n => ?_)
  have h := Finset.sum_range_sub' (fun i => 1 / (i+1:ℝ)) n
  simp only [Nat.cast_add,Nat.cast_one] at h
  unfold diff
  rw [h]
  simp; positivity

lemma piece_pay (hp : Fit p z K) (n : ℕ) :
    Funds hp.plane.law (piece n) (2*K^2*diff n) := by
  refine ((hp.hinge_fund (show 0 < (n+1:ℝ) by positivity)).scale (sq_nonneg _)).mono ?_
  unfold diff
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity


end Kurt

namespace Fit
variable (hp : Fit p z K)

lemma fourth :
    Integrable (fun v => (1+v.1^2)^2) hp.plane.law := by
  have s := Funds.series (by intro; unfold Kurt.piece hinge; fun_prop) Kurt.nn
    (Kurt.piece_pay hp) Kurt.sum (Kurt.diff_sum.mul_left _)
  exact ((((Funds.const 1).add s).scale (show (0:ℝ) ≤ 1024 by norm_num)).down
    (by fun_prop) (fun _ => sq_nonneg _) Kurt.majorant).integrable

lemma control {e : ℝ} (ep : 0 < e) :
    ∃ c > 0, ∀ {r : ℝ} {f g : Velo.Label} {X Y},
      hp.Read r f X → hp.Read r g Y →
      (∀ v, |f v-g v| ≤ q.δ d * (c*(1+v.1^2))) → Capped (X.d Y) e := by
  obtain ⟨K₀,w⟩ : ∃ K₀, Funds hp.plane.law (fun v => (1+v.1^2)^2) K₀ :=
    ⟨_, hp.fourth, le_rfl⟩
  obtain ⟨c,pos,small⟩ : ∃ c > 0, (q.δ d*c)^2 * K₀ ≤ e^2 := by
    let f := fun c => (q.δ d*c)^2 * K₀
    have fc : ContinuousAt f 0 := by unfold f; fun_prop
    have n : ∀ᶠ c in 𝓝[>] (0:ℝ), f c < e^2 :=
      fc.tendsto.mono_left nhdsWithin_le_nhds |>.eventually
        (gt_mem_nhds (by simp [f]; positivity))

    obtain ⟨c,cpos,h⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0<c from self_mem_nhdsWithin).and n).exists
    exact ⟨c,cpos,h.le⟩
  refine ⟨c,pos, ?_⟩
  intro r f g X Y x y le
  have s := Capped.st (x.distance y) |>.mono
    (((w.scale (sq_nonneg (q.δ d*c))).pay (hp.plane.distance x.pl y.pl)
      (fun v => by
        rw [← mul_pow,mul_assoc,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (le v) 2)).trans small)
  xrtrop +cash only [ep,s]


lemma lag {f g : Velo.Label} {X Y} (x : hp.Draw f X) (y : hp.Draw g Y)
    (h : ∀ v, |f v - g v| ≤ q.δ d * (d.N * max (|v.1|-q.C) 0 + 4*|v.1|)) :
    Capped (X.d Y) (10*room d q K) := by
  have ht := hp.hinge_fund q.clip
  rw [div_eq_mul_inv, ← Strip.tail] at ht
  let B := (q.δ d)^2 * (2*(d.N:ℝ)^2 * (2*(K*q.tail)^2) + 32*K^2)
  have fund : Funds hp.plane.law (fun v =>
      (q.δ d)^2 * (2*(d.N:ℝ)^2 * hinge (|v.1|-q.C) + 32*v.1^2)) B :=
    ((ht.scale (by positivity)).add (hp.speed_fund.scale (by positivity))).scale (sq_nonneg _)
  have cost : D (hp.plane.render f) (hp.plane.render g) ≤ B := by
    refine fund.pay (hp.plane.distance x.pl y.pl) fun v => ?_
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (h v) 2).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [hinge, ← sq_abs v.1]
    linear_combination sq_nonneg ((d.N:ℝ)*max (|v.1|-q.C) 0 - 4*|v.1|)

  have bound : B ≤ (10 * room d q K)^2 := by
    have := q.clip
    have := q.tail_pos
    apply sub_nonneg.mp
    unfold B room
    ring_nf
    positivity
  have s := (Capped.st (x.seen.D y.seen)).mono (cost.trans bound)
  xrtrop +cash only [s,(room_bounds d q hp.one).1]

end Fit
