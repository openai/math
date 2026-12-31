module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Displays
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeDepth
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Paste
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Rim

open MeasureTheory.Langlands
open Filter _root_.MeasureTheory ArithmeticIntersections
open scoped Classical

variable {K : Sky} {H : GField} {L : ℝ}
  {π : K.G →ₜ* H.G} {s : Side} {C : Set H.G}
  {X : Shape K} {I : FBand L} {a : ℝ}

variable {S : Static} {F : Surface K S} {A : Alphabet}
  {x : (F.slot X).Flag A} {M : H.G → S.Flag A} {κ : ℝ}

/-! From a rim-law bound on a deck-flat band to cheap approximations
of the marker on **any** regular prefix thereof. -/

section

variable {U : Screen S} {u y : U.Flag A} {T D : ℝ}

def reel (u : U.Flag A) (T : ℝ) : U.Flag A :=
  (u ⊓ .constant T) ⊔ .constant (-T)

theorem reel_range (u : U.Flag A) (hT : 0 ≤ T) : (reel u T).InRange (-T) T := by
  unfold reel
  rw [Score2.toScore_sup, Score2.toScore_inf, Score2.toScore_constant, Score2.toScore_constant]
  exact Score.inRange_clip _ (neg_le_self hT)

theorem flag_reel {V} (b : Beam U V) (u : U.Flag A) (T : ℝ) :
    b.flag (reel u T) = reel (b.flag u) T := by
  simp [reel]

/-- Fourth moment bound. -/
def Mild (y : U.Flag A) (D : ℝ) : Prop :=
  Integrable (fun z : ℝ => z ^ 4) y.law ∧ (∫ z : ℝ, z ^ 4 ∂y.law) ≤ D

private theorem pointwise {a b : ℝ} (hT : 0 < T) (lo : b + -κ ≤ a) (hi : a ≤ b) :
    (max (min a T) (-T) - b)^2 ≤ κ^2 + b^4 / T^2 := by
  let c := max (min a T) (-T)
  change (c-b)^2 ≤ _
  have good (hc : a ≤ c) (hc' : c ≤ b) : (c-b)^2 ≤ κ^2 + b^4/T^2 := by
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [← neg_sq (c-b)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have tail (hb : T^2 ≤ b^2) (hc : (c-b)^2 ≤ b^2) :
      (c-b)^2 ≤ κ^2 + b^4/T^2 := by
    refine hc.trans (le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _)))
    rw [le_div_iff₀ (by positivity), show b^4 = b^2 * b^2 by ring]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  rcases le_total a T with ha | ha
  · rcases le_total (-T) b with hb|hb
    · apply good
      · exact (min_eq_left ha).ge.trans (le_max_left ..)
      · exact max_le ((min_le_left ..).trans hi) hb
    have he : c = -T := max_eq_right ((min_le_left ..).trans (hi.trans hb))
    apply tail (by nlinarith)
    rw [he]
    nlinarith
  · have he : c = T := by simp [c, ha, neg_le_self hT.le]
    apply tail (pow_le_pow_left₀ hT.le (ha.trans hi) _)
    rw [he]
    nlinarith

theorem reel_close (hT : 0 < T) (lo : y.addConst (-κ) ≤ u) (hi : u ≤ y)
    (hy : Mild y D) :
    dist (reel u T) y ≤ Real.sqrt (κ^2 + D/T^2) := by
  let G := u.pairGrid y
  have a : G.Realizes u.toScore Prod.fst := u.realizes_fst y
  have b : G.Realizes y.toScore Prod.snd := u.realizes_snd y
  have c : G.Realizes (reel u T).toScore (fun z => max (min z.1 T) (-T)) := by
    simp only [reel, Score2.toScore_sup, Score2.toScore_inf, Score2.toScore_constant]
    exact (a.inf (G.realizes_constant _)).sup (G.realizes_constant _)
  rw [Score2.dist_eq, c.d2 b]
  apply Real.sqrt_le_sqrt
  let f (t : ℝ) := κ^2 + t^4/T^2
  have i : Integrable f y.law := (integrable_const _).add (hy.1.div_const _)
  have i' : Integrable (fun z => f z.2) G.law := by
    rw [b.law] at i
    exact i.comp_aemeasurable measurable_snd.aemeasurable
  refine (integral_mono_ae (((c.memLp (reel u T).l2).sub (b.memLp y.l2)).integrable_sq) i'
    ?_).trans ?_
  · have hl : y.toScore.addConst (-κ) ≤ u.toScore := by
      rw [← Score2.toScore_addConst]
      exact lo
    filter_upwards [((b.addConst (-κ)).le_iff a).mp hl, (a.le_iff b).mp hi] with z hz hz'
    exact pointwise hT hz hz'
  · calc
      _ = ∫ t, f t ∂y.law := by
          rw [b.law] at i ⊢
          rw [integral_map measurable_snd.aemeasurable i.aestronglyMeasurable]
      _ ≤ _ := by
          unfold f
          rw [integral_add (integrable_const _) (hy.1.div_const _), integral_const,
            integral_div, Score.law_real_univ, smul_eq_mul]
          exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (U.rk_le_one _))
            (div_le_div_of_nonneg_right hy.2 (sq_nonneg _))

end

theorem sandwich (hf : F.SlotLaw) (x : (F.slot X).Flag A) (hκ : 0 ≤ κ) :
    x.addConst (-κ) ≤ (F.age X).scale κ + x ∧
    (F.age X).scale κ + x ≤ x := by
  have h := ((hf.isAge X (A:=A)).inRange.scale hκ)
  rw [mul_zero, mul_neg_one] at h
  constructor
  · change (x.addConst _).toScore ≤ (_ + x).toScore
    rw [Score2.toScore_addConst, Score2.toScore_add, Score2.toScore_scale,
      Score.addConst_eq_add, add_comm]
    exact add_le_add h.1 le_rfl
  · change (_ + x).toScore ≤ x.toScore
    rw [Score2.toScore_add, Score2.toScore_scale]
    exact (add_le_add h.2 le_rfl).trans_eq (zero_add _)

variable {Y : Shape K} {T D : ℝ}

theorem bill_crop (hf : F.SlotLaw) (p : Y.Starts X) (e : Y.side = X.side)
    (hY : Y.Regular) (hX : X.Regular) (v : (F.slot X).Cut A) :
    (F.fee Y).bill ((F.crop p).cut v) ≤
      (F.fee X).bill v + ↑(Y.energy + X.otherMass * Y.mass : ℝ) := by
  calc
    _ ≤ (F.fee X).bill (F.into p ((F.crop p).cut v)) := by
      rw [hf.bill_into p e hY hX]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr
        (mul_nonneg (p.spread_nonneg e) (rk_nonneg _)))
    _ ≤ (F.fee X).bill (F.into p (⊤ : (F.slot Y).Cut A)) + (F.fee X).bill v := by
      rw [hf.into_crop]
      exact (le_add_of_nonneg_left ((F.fee X).bill_nonneg _)).trans
        ((F.fee X).bill_submod _ _)
    _ ≤ _ := by
      rw [add_comm, hf.bill_into_top p e hY hX]
      refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl ?_))
      exact mul_le_mul_of_nonneg_right (sub_le_self _ Y.otherMass_nonneg) Y.mass_nonneg

private theorem accrues_const (hT : 0 ≤ T) (x : ℝ) :
    Accrues (volume.restrict (Set.Ioc (-T) T)) (fun _ => ↑x) ↑(2*T*x : ℝ) := by
  simpa [Real.volume_real_Ioc, max_eq_left (add_nonneg hT hT), two_mul] using
    Accrues.const (volume.restrict (Set.Ioc (-T) T)) x

theorem toll_crop (hf : F.SlotLaw) (p : Y.Starts X) (e : Y.side = X.side)
    (hY : Y.Regular) (hX : X.Regular) (hT : 0 ≤ T)
    (hx : x.InRange (-T) T) :
    (F.fee Y).toll T ((F.crop p).flag x) ≤
      (F.fee X).toll T x + ↑(2*T * (Y.energy + X.otherMass * Y.mass) : ℝ) := by
  refine ((F.fee Y).toll_accrues ((F.crop p).flag_inRange hx)).mono
    (((F.fee X).toll_accrues hx).add (accrues_const hT _)) ?_
  intro t
  simp only [Beam.ge_flag]
  exact bill_crop hf p e hY hX _

/-- A score squeezed under the target, whose clipping is cheap. -/
def Proxy {U : Screen S} (f : Fee U) (y : U.Flag A) (κ T B : ℝ) : Prop :=
  ∃ z : U.Flag A, y.addConst (-κ) ≤ z ∧ z ≤ y ∧ f.toll T (reel z T) ≤ ↑B

/-- Approximate a marker on a prefix. It suffices to budget age-wound
markers on the full flat band (e.g. via `Law.bound`). -/
theorem approximate (hf : F.SlotLaw) (p : Y.Starts X) (e : Y.side = X.side)
    (hY : Y.Regular) (hX : X.Regular)
    (h : Flat X s π C I a) (hκ : 0 ≤ κ) (hT : 0 < T) {q : ℝ}
    (pay : ∀ x : (F.slot X).Flag A, Displays F s π C M x →
      (F.fee X).pay (reel ((F.age X).scale κ + x) T) ≤ ↑q)
    {y : (F.slot Y).Flag A} (hy : Displays F s π C M y) :
    Proxy (F.fee Y) y κ T (q + T*X.energy + 2*T*(Y.energy + X.otherMass * Y.mass)) := by
  obtain ⟨x,hx⟩ := exists_displays hf X s π C M
  have he : (F.crop p).flag x = y := by
    apply (hx.crop hf p).unique hy hf
    filter_upwards [p, h.labels] with t ht hl hne
    exact hl ((lt_of_le_of_ne (Y.thick.nonneg t) hne.symm).trans_le ht).ne'
  let u := (F.age X).scale κ + x
  have hr := reel_range u hT.le
  refine ⟨(F.crop p).flag u, ?_, ?_, ?_⟩
  · rw [← he, ← Beam.flag_addConst]
    exact (F.crop p).flag_mono (sandwich hf x hκ).1
  · rw [← he]
    exact (F.crop p).flag_mono (sandwich hf x hκ).2
  · rw [← flag_reel]
    refine (toll_crop hf p e hY hX hT.le hr).trans ?_
    rw [Fee.toll, hf.fee_total hX, EReal.coe_add (_ + _), EReal.coe_add q]
    exact add_le_add (add_le_add (pay x hx) le_rfl) le_rfl

variable {U : Screen S} {f : Fee U} {y : U.Flag A} {B : ℝ}

theorem Proxy.near (hp : Proxy f y κ T B) (hT : 0 < T) (hy : Mild y D) :
    ∃ z : U.Flag A, z.InRange (-T) T ∧ f.toll T z ≤ ↑B ∧
      dist z y ≤ Real.sqrt (κ^2 + D/T^2) := by
  obtain ⟨z, lo, hi, hz⟩ := hp
  exact ⟨_, reel_range z hT.le, hz, reel_close hT lo hi hy⟩

open Set

theorem sample_bill {a b} (ha : -T ≤ a) (hab : a < b) (hb : b ≤ T)
    (h : f.toll T (reel y T) ≤ ↑B) :
    ∃ t ∈ Ioc a b, f.bill (y.ge t) ≤ ↑(B / (b-a) : ℝ) := by
  let z := reel y T
  have i := Accrues.of_nonneg (μ := volume.restrict (Ioc a b))
    (f.measurable_bill z).aemeasurable (.of_forall fun _ => f.bill_nonneg _)
  obtain ⟨t, ht, ht'⟩ := i.exists_le
    (by simpa [Measure.restrict_eq_zero] using hab)
    (ae_restrict_mem measurableSet_Ioc)
    (a := B/(b-a)) (by
      rw [← i.eq]
      simp only [measureReal_restrict_apply_univ, Real.volume_real_Ioc,
        max_eq_left (sub_nonneg.mpr hab.le), mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
      exact (f.bill_integral_le_toll (reel_range y (by linarith)) measurableSet_Ioc
        (Ioc_subset_Ioc ha hb)).trans h)
  have hz : z.toScore = y.clip (-T) T := by simp [z,reel,Score.clip]
  rw [hz,Score.ge_clip,ite_eq_right (ha.trans_lt ht.1).not_ge,ite_eq_left (ht.2.trans hb)] at ht'
  exact ⟨t,ht,ht'⟩

theorem Proxy.sample (hp : Proxy f y κ T B)
    {a b} (ha : -T ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∃ v, y.ge (b+κ) ≤ v ∧ v ≤ y.ge a ∧ f.bill v ≤ ↑(B / (b-a) : ℝ) := by
  obtain ⟨z, lo, hi, hz⟩ := hp
  obtain ⟨t, ht, ht'⟩ := sample_bill ha hab hb hz
  have hl : y.ge (t+κ) ≤ z.ge t := by
    have h : (y.addConst (-κ)).ge t ≤ z.ge t := lo t
    rwa [Score2.toScore_addConst,Score.ge_addConst,sub_neg_eq_add] at h
  exact ⟨_, (y.ge_antitone (by gcongr; exact ht.2)).trans hl,
    (hi t).trans (y.ge_antitone ht.1.le), ht'⟩

/-- Cheap cut near a specified level. Use the left flank to avoid
any atom at the target level. -/
theorem Proxy.cut (hp : Proxy f y κ T B) (hκ : 0 < κ)
    {t} (ht : -T ≤ t - 2*κ) (ht' : t - κ ≤ T) :
    ∃ v, rdist (y.ge t) v ≤ y.law.real (Ico (t-2*κ) t) ∧ f.bill v ≤ ↑(B/κ : ℝ) := by
  obtain ⟨v,h₁,h₂,h₃⟩ := hp.sample ht (by linarith) ht'
  rw [sub_add_cancel] at h₁
  rw [show t - κ - (t-2*κ) = κ by ring] at h₃
  refine ⟨v,?_,h₃⟩
  have le : t - 2 * κ ≤ t := by linarith
  rw [rdist_of_le h₁, ← Ici_sdiff_Ici,
    measureReal_sdiff (Ici_subset_Ici.mpr le) measurableSet_Ici, Score.law_real_Ici,
    Score.law_real_Ici]
  exact sub_le_sub (rk_mono h₂) le_rfl

open scoped ENNReal

/-- A displayed marker has the common law of its static pieces
(or zero, in the empty slot). -/
theorem Displays.law_eq (hx : Displays F s π C M x) (hf : F.SlotLaw)
    (hc : ∀ᵐ z ∂K.κ, X.thick z ≠ 0 → label s π z ∈ C)
    {μ : Measure ℝ} (hμ : ∀ b ∈ C, (M b).law = μ) :
    x.law = ENNReal.ofReal (F.slot X).rank • μ := by
  let := Fintype.ofFinite C
  let p := partition_of_labels hc
  let t := hf.split p
  have weight (i : C) : 0 ≤ X.weights (fun b : C => grain s π X b) i := t.nonneg i
  rw [t.law_eq x, t.rank_eq,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (weight i) (Rack.rank_nonneg _)),
    Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : (F.proj p i).flag x = (F.slot _).play (M i) :=
    (displays_iff_grain hf).mp hx i i.property
  have e : ENNReal.ofReal (X.weights (fun b : C => grain s π X b) i) = ↑(t.mass i) :=
    @ENNReal.ofReal_coe_nnreal (t.mass i)
  rw [h,Screen.law_play,hμ i i.property, ENNReal.ofReal_mul (weight i), mul_smul, e]
  rfl

theorem Displays.mild (hx : Displays F s π C M x) (hf : F.SlotLaw)
    (hc : ∀ᵐ z ∂K.κ, X.thick z ≠ 0 → label s π z ∈ C)
    {μ : Measure ℝ} (hμ : ∀ b ∈ C, (M b).law = μ)
    (i : Integrable (fun z : ℝ => z^4) μ)
    (d : (∫ z : ℝ, z^4 ∂μ) ≤ D) :
    Mild x D := by
  rw [Mild, hx.law_eq hf hc hμ]
  rcases (F.slot X).rank_spec with e|e
  · have : 0 ≤ D := (integral_nonneg (fun z : ℝ => by positivity : ∀ z : ℝ, 0 ≤ z^4)).trans d
    simp [e,this]
  · simp [e,i,d]

end Rim
end OAI.NumberTheory.Langlands.GaloisReciprocity
