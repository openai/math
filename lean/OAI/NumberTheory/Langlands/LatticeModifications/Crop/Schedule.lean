module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Scan
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Blade
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.PrepAPI

/-!
# Numeric regime for sweep and blade
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real

open Rates Filter

section

variable {Leg : Type} [Fintype Leg] {clk : ClockData Leg} {h : Chassis clk}
variable {ι : Type} [Fintype ι]

def offered (j : LeafJob h) (c : ℝ) := tariff j.m j.score (c*j.aperture)

def roll (J : ι → LeafJob h) (c : ℝ) :=
  Quote.combine Finset.univ (fun i => offered (J i) c)

abbrev dueMass (J : ι → LeafJob h) := ∏ i, (J i).mass

structure Ready (j : LeafJob h) (w : ℝ) : Prop where
  numbers : Numbers j
  regime {H} : 0 < H → Regime j.m j.score H (w*H)

private lemma job_cost {j : LeafJob h} {w : ℝ} (r : Ready j w) (c : ℝ)
    (he : (offered j c).e ≤ 1) :
    j.mass ≤ exp (offered j c).e * (offered j c).p := by
  have h := (r.regime one_pos).tail_close
  let q := offered j c
  change |q.p - j.mass| ≤ q.e / 2 * j.mass at h
  change q.e ≤ 1 at he
  have hhalf : j.mass / 2 ≤ q.p := by
    linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_right he j.mass_pos.le]
  have nn : 0 ≤ q.e := (allowance_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp q.e)
    (le_trans (by positivity) hhalf))
  linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left hhalf nn]


private lemma pricing {J : ι → LeafJob h} {c w : ℝ} (r : ∀ i, Ready (J i) w)
    (he : (roll J c).e ≤ log 2) :
    0 ≤ (roll J c).e ∧ (roll J c).r ≤ 2*dueMass J ∧ dueMass J ≤ 2*(roll J c).p := by
  let q i := offered (J i) c
  change (∑ i, (q i).e) ≤ _ at he
  have nn i : 0 ≤ (q i).e := (allowance_pos _).le
  have hn : (∏ i, exp (q i).e) ≤ 2 :=
    (exp_sum ..).symm.trans_le ((exp_le_exp.mpr he).trans_eq (exp_log (by norm_num)))
  have hp : 0 ≤ (roll J c).p := Finset.prod_nonneg fun i _ => ((J i).m.leafTail_pos _).le
  refine ⟨Finset.sum_nonneg fun i _ => nn i,
    le_trans ?_ (mul_le_mul_of_nonneg_right hn (Finset.prod_nonneg fun i _ => (J i).mass_pos.le)),
    le_trans ?_ (mul_le_mul_of_nonneg_right hn hp)⟩
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun i _ => (premium_pos ..).le)
    exact fun i _ => mul_le_mul_of_nonneg_right
      ((add_comm 1 (q i).e).trans_le (add_one_le_exp _)) (J i).mass_pos.le
  · change _ ≤ _ * ∏ i, (q i).p
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => (J i).mass_pos.le) (fun i hi =>
      job_cost (r i) c ((Finset.single_le_sum (fun j _ => nn j) hi).trans (he.trans ?_)))
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

structure Schedule (J : ι → LeafJob h) (w c α ε : ℝ) : Prop where
  width : 1 ≤ w
  cap : 0 ≤ c
  ready : ∀ i, Ready (J i) w
  sweep : SweepQuote (roll J c) w (dueMass J) α ε

lemma Schedule.blade {J : ι → LeafJob h} {w ε : ℝ}
    (h : Schedule J w 0 (1/4) ε) (he : 0 < ε) :
    BladeQuote (roll J 0) w (dueMass J) ε :=
  ⟨h.sweep.billed,h.width,by simp [roll,Quote.combine,offered,tariff],he.le,
    h.sweep.error.trans (mul_le_mul_of_nonneg_right
      (by linarith only [min_le_left ε (1/2),he]) h.sweep.billed.le)⟩

variable [PrepAPI] {I : Type*} {U : UFrame I}
variable {κ : I → Type} [∀ i, Fintype (κ i)] {J : ∀ i, κ i → LeafJob h}

lemma ready (hj : FastJobs U J) {w : ℝ} (hw : 1 ≤ w) :
    ∀ᶠ i in U.f, ∀ j, Ready (J i j) w := by
  refine hj.all (Ready · w) (fun x => ?_)
  filter_upwards [PrepAPI.numbers h x,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).comp (tendsto_comap (f := Micro.M))).eventually
      (eventually_ge_atTop w)] with m hn hM
  exact fun l s hs => ⟨hn l s,fun hH => ⟨(hn l s).massive,hs,hH,
    le_mul_of_one_le_left hH.le hw,mul_le_mul_of_nonneg_right hM hH.le⟩⟩


lemma schedule (hj : FastJobs U J) {c α ε : ℝ}
    (hc : 0 ≤ c) (ha : 0 < α) (hb : α ≤ 1/4) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∃ w, Schedule (J i) w c α ε := by
  obtain ⟨B,bd⟩ := hj.aperture
  let w := max 1 (8*(1+c*B))
  have hw : 1 ≤ w := le_max_left ..
  filter_upwards [bd, ready hj hw, hj.small.eventually
    (ge_mem_nhds (show 0 < min (log 2) (min ε (1/2)*α/4) by positivity))]
      with i bi ri ei
  change (roll (J i) c).e ≤ _ at ei
  obtain ⟨e,e'⟩ := le_min_iff.mp ei
  obtain ⟨nn,big,small⟩ := pricing ri e
  have p : 0 < dueMass (J i) := Finset.prod_pos fun k _ => (J i k).mass_pos
  refine ⟨w,hw,hc,ri,p,ha,?_,?_,?_⟩
  · linear_combination small / 2 + 2 * dueMass (J i) * hb
  · refine le_trans ?_ (le_max_right ..)
    change 8 * (1 + ∑ k, c * _) ≤ _
    rw [← Finset.mul_sum]
    linear_combination 8*c*bi
  · linear_combination 2 * (roll (J i) c).e * big + 4 * dueMass (J i) * e'

end

open EN Lab FB

variable {Leg : Type} [Fintype Leg] {clk : ClockData Leg} {h : Chassis clk}
variable {ι : Type} [Fintype ι] {J : ι → LeafJob h}
variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
variable {P : Pool} {A : Row (FB C)}

variable {v : Season Ω (system C) P} {w c α ε : ℝ}

lemma Woven.congr {q : Quote} {f} {d d' : P.Token → Cut A}
    (h : Woven v w A q f d) (e : ∀ x k, P.admits x k → d k = d' k) :
    Woven v w A q f d' := by
  obtain ⟨z,u,h⟩ := h
  have a t x k (hk : P.admits x k) :
      aim A w q d z t k = aim A w q d' z t k := by unfold aim; rw [e x k hk]
  exact ⟨z,u,{ h with
    target_thin hk := (a _ _ _ hk) ▸ h.target_thin hk
    hit hk := (a _ _ _ hk) ▸ h.hit hk
    sold hk := (e _ _ hk) ▸ h.sold hk }⟩

variable [VelocityKit.{0}]

def Air (J : ι → LeafJob h) (D : Vox R p C) :=
  ∀ i, D.OnAir h (J i).x (J i).m

lemma Singer.show [KnifeAPI] [StuntAPI] [PrepAPI]
    (q : Singer R p C)
    (s : Schedule J w c α ε) (hc : (system C).Convolution)
    (air : Air J q.vox)
    {L : Lab K} (a : Parts L (fun i => (J i).lab R))
    (l : ∀ i, Lane P (J i) p)
    (valid : ∀ i, (l i).Valid (q.ink v) q.choir)
    (cap : ∀ i x, P.active x → |(l i).correction x| ≤ c * P.H x * (J i).aperture) :
    Woven v w (q.row L) (roll J c) (fun x => ∑ i, (l i).correction x)
      (fun k => strum q.vox J a (fun i => (l i).route k)) := by
  have wp := one_pos.trans_le s.width
  rw [← Finset.sum_fn]
  refine q.collect wp hc a (fun i => offered (J i) c) (fun i => (l i).correction)
    (fun i k => (J i).cut q.vox ((l i).route k)) ?_
  intro i
  have g := PrepAPI.prepare q.vox (s.ready i).numbers q.valid.choir (air i) (valid i)
  refine (q.single g (fun x hx => (s.ready i).regime (P.pos hx)) wp
    (mul_nonneg s.cap (J i).aperture_nonneg) ?_).congr (fun x k hk => ?_)
  · simpa only [mul_right_comm c] using cap i
  · exact (q.vox.leaf_eq _ ((air i).taut (fun r =>
      ⟨((valid i).pose hk r).sane,((valid i).pose hk r).bounded⟩)) _).symm

omit [LMS.CompletionTheory] in
lemma broadcast [FeedbackKit] {f : Fleet R p} (hf : f.Rigorous)
    {I : Type*} {U : UFrame I} {κ : I → Type} [∀ i, Fintype (κ i)]
    {J : ∀ i, κ i → LeafJob h} (hj : FastJobs U J) :
    ∀ᶠ i in U.f, ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C}, f.has D → Air (J i) D := by
  let goal (j : LeafJob h) :=
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
      f.has D → D.OnAir h j.x j.m
  have k := hj.all goal (fun x => (FeedbackKit.feedback f hf h x).mono
    (fun _ k _ _ _ => k))
  filter_upwards [k] with i hi
  intros; rename_i e
  exact fun j => hi j e

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
