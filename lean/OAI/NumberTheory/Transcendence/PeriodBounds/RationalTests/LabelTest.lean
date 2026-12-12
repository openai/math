module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.WordGrouping
import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.LabelBounds
import OAI.NumberTheory.Transcendence.TensorRate.Blocks
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.DirectSum

/-!
## The label test

Proof module for Force (`Forcing`) and Tub (`Reorder`, `GroupBound`).
Adaptation in N19: separately expose the padding argument in
`blocks`, `wordType` estimates and more precise word alignment.
Statements like those in Words, but here generic for K;
~6 lines adapted to expose the precise alignment;
~2 line analogue from earlier version of this file (expansion).
Some similarity in alignment step to RationalTests.Glass flake.

* Capped labels at binary by the product test.
* Capped labels generally by powering.
* Equivalent blocks of tensors amount to adjoinder of a label.
* Thus direct sum rule by powering (word types).

Adapted from Schanuel.ThermalPrice
(especially Label → bit arguments,
Direct/Sparse ideas → Blocks,
Words and Direct → final multinomial argument).
Also RationalTests.CostBounds.
Here treat both kinds of place together and consider any
admissible prices, on any finite site set.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical
open MeasureTheory Tub

variable {K : Type} [Field K] [NumberField K] {B : ConicProfile K} {t : ℝ}
variable {s u : Finset Plane} {v : Place K}
variable {X Y I J : Type}

-- As PeriodRelations/Schanuel/{TensorPrice.Mask (packaged),ThermalPrice.Label}
omit [NumberField K] in
public lemma shared_map {D : Type} [Field D] (σ : K →+* D) (J I : Type) :
    σ ∘ shared J I K = shared J I D := by
  ext; simp [shared, apply_ite σ]

omit [NumberField K] in
public lemma cold_label (B : ConicProfile K) (s : Finset Plane) (I : Type) [Fintype I] [Nonempty I] :
    B.ρ (sh s I) (shared _ _ K) = (Fintype.card I : ℝ) ^ width s := by
  rw [← cold_send, shared_map, label_cold _ B.tight]

section Label
variable (I) [Fintype I] [Nonempty I]

private lemma width_nn (ht : 0 < t) :
    0 ≤ width u + shiftRate v t := by
  unfold shiftRate
  exact add_nonneg (OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_nonneg _) (by split <;> positivity)

private lemma labelCap (B : ConicProfile K) (v : Place K) (t : ℝ) (hu : u.Nonempty) :
    cap B v t (sh u I) (shared _ _ K) = (Fintype.card I : ℝ) ^ (width u + shiftRate v t) := by
  let : Nonempty u := hu.to_subtype
  rw [cap,cold_label,shiftRate,Real.rpow_add (by positivity)]
  congr 1
  cases v with
  | inf a =>
    rw [F_inf, ite_eq_left (by rfl), shared_map, ← label_length u I,
      ← Real.rpow_natCast_mul (eu_nonneg _)]
    push_cast; rw [show 2 * (t/2) = t by ring]
  | fin c =>
    let := nv c
    have e : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm (shared u I K) = 1 := by
      refine le_antisymm ?_ ?_
      · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_le (by norm_num) (fun _ => by unfold shared; split <;> simp)
      · simpa [shared] using OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.norm_le_vectorSupNorm (shared u I K) (fun _ => Classical.arbitrary I)
    rw [F_fin,e, ite_eq_right (by simp), Real.one_rpow, Real.rpow_zero]

end Label

namespace Ad

variable (p : Ad B v t s) (ht : 0 < t)
include ht

lemma trust : PriceExtensionBound B v t s p.val := p.property.trust ht

def bit (p : Ad B v t s) (u : Finset Plane) (I : Type) [Finite I] [Nonempty I] :=
  p.val.ρ (sh u I) (shared _ _ K)

omit ht in
private lemma lsupp (us : u ⊆ s) : (sh u I).supp ⊆ s :=
  (sh_supp ..).trans us

lemma bit_pos (us : u ⊆ s) (I : Type) [Finite I] [Nonempty I] : 0 < p.bit u I :=
  p.property.pos ht (lsupp us)
    (TensorPrice.Raw.obj_ne.mp (TensorPrice.Raw.label_ne K (Subtype.val : u → Plane) I))

lemma bit_le (us : u ⊆ s) (hu : u.Nonempty) (I : Type) [Fintype I] [Nonempty I] :
    p.bit u I ≤ (Fintype.card I : ℝ) ^ (width u + shiftRate v t) := by
  rw [← labelCap I B v t hu]
  exact (p.property.le_peak _ (lsupp us) _).trans ((market B v ht).upper ..)

lemma bit_mono (us : u ⊆ s) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (h : Fintype.card I ≤ Fintype.card J) :
    p.bit u I ≤ p.bit u J := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let g : (u → I) → (u → J) := fun x => f ∘ x
  have hl : (sh u I).Local (sh u J) g :=
    fun _ _ _ h i hi => congrArg f (h i hi)
  have hg : Function.Injective g := fun _ _ h => funext fun i => f.injective (congrFun h i)
  have e : shared u J K ∘ g = shared u I K := by ext; simp [shared,g]
  unfold bit
  rw [← e]
  exact (p.trust ht).pull_le (lsupp us) (lsupp us) hl hg _

open TensorPrice in
lemma bit_pow (us : u ⊆ s) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    p.bit u I ^ n = p.bit u (Fin n → I) := by
  have h := (Raw.label_pow K (X := I) (Subtype.val : u → Plane) n).symm
  rw [← Raw.power_obj] at h
  obtain ⟨e,he,hx⟩ := Raw.iso_of h (Raw.label_ne _ _ _)
  unfold bit
  rw [← p.property.pow _ (lsupp us)]
  symm
  rw [show shared u (Fin n → I) K = tpow (shared u I K) n ∘ e from funext hx]
  exact (p.trust ht).equiv (lsupp us) ((Layout.supp_pow ..).trans (lsupp us)) e he _

lemma atCap (us : u ⊆ s) (hu : u.Nonempty)
    (hb : p.bit u (Fin 2) = (2 : ℝ) ^ (width u + shiftRate v t)) :
    AtCap B v t u p.val := by
  intro X _ _
  rw [labelCap _ _ _ _ hu]
  let w := width u + shiftRate v t
  have hw : 0 ≤ w := width_nn ht
  refine le_antisymm (p.bit_le ht us hu X) ?_
  by_contra! hn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((2:ℝ) ^ w)
    ((one_lt_div (p.bit_pos ht us X)).mpr hn)
  change _ < ((_ ^ w) / _) ^ n at hn
  rw [div_pow, lt_div_iff₀ (pow_pos (p.bit_pos ht us X) n),
    Profile.pow_rpow_comm (by positivity)] at hn
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near (x := Fintype.card X ^ n)
    (by exact Nat.succ_le_of_lt (by positivity)) (show 1 < 2 by decide)
  have pm := p.bit_mono ht us (I := Fin m → Fin 2) (J := Fin n → X)
    (by simpa)
  rw [← bit_pow _ ht us, ← bit_pow _ ht us, hb, Profile.pow_rpow_comm (by positivity)] at pm
  rw [pow_succ'] at hi
  refine hn.not_ge ((Real.rpow_le_rpow (by positivity)
    (show (Fintype.card X : ℝ)^n ≤ 2 * 2^m by exact_mod_cast hi.le) hw).trans ?_)
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left pm (by positivity)

lemma cont [Finite X] [Nonempty X] (L : Layout Plane X) (hL : L.supp ⊆ s) (x) :
    Continuous (fun p : Ad B v t s => Real.log (p.val.ρ L x)) := by
  by_cases hx : x = 0
  · simp_rw [hx, show ∀ p : Ad B v t s, p.val.ρ L 0 = 0 from fun p => p.property.zero _]
    exact continuous_const
  exact ((Slip.continuous_ρ L x).comp continuous_subtype_val).log
    (fun p => (p.property.pos ht hL hx).ne')

lemma eval_int (μ : Measure (Ad B v t s)) [IsProbabilityMeasure μ] [Finite X] [Nonempty X]
    (L : Layout Plane X) (hL : L.supp ⊆ s) (x) :
    Integrable (fun p => Real.log (p.val.ρ L x)) μ := by
  have : CompactSpace (Ad B v t s) :=
    isCompact_iff_compactSpace.mp ((market B v ht).compact s)
  exact (cont ht L hL x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma force (μ : (w : Place K) → Measure (Ad B w t s)) [∀ w, IsProbabilityMeasure (μ w)]
    (hp : p ∈ (μ v).support)
    (us : u ⊆ s) (hu : u.Nonempty) (h : Test B t s μ u) :
    AtCap B v t u p.val := by
  let f (w : Place K) (q : Ad B w t s) := Real.log (q.bit u (Fin 2))
  let c (w : Place K) := Real.log ((2 : ℝ) ^ (width u + shiftRate w t))
  let b := B.log (sh u (Fin 2)) (shared _ _ K)
  let R := t/2 * Real.log 2
  change R ≤ ∑' w : Place K, w.weight * ((∫ q, f w q ∂(μ w)) - b) at h
  have sm := (not_imp_comm.mp tsum_eq_zero_of_not_summable) ((show 0 < R by unfold R; positivity).trans_le h).ne'
  have sc : HasSum (fun w : Place K => w.weight * (c w - b)) R := by
    have eb : b = Real.log ((2 : ℝ) ^ width u) :=
      congrArg Real.log (by simpa [ConicProfile.ρ] using cold_label B u (Fin 2))
    refine (allowance K R).congr_fun fun w => ?_
    rw [eb]
    unfold c
    simp only [Real.log_rpow (by norm_num : (0:ℝ) < 2), shiftRate, R]
    split <;> ring
  have bd w q : f w q ≤ c w :=
    Real.log_le_log (q.bit_pos ht us _) (by simpa using q.bit_le ht us hu (Fin 2))
  have fi w : Integrable (f w) (μ w) := eval_int ht _ _ (lsupp us) _
  have av w : ∫ q, f w q ∂(μ w) ≤ c w := by
    simpa using integral_mono (fi w) (integrable_const (c w)) (bd w)
  have e : ∫ q, f v q ∂(μ v) = c v := by
    by_contra ne
    refine h.not_gt (hasSum_lt (i := v) (fun w => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (av w) _) w.weight_pos.le) ?_ sm.hasSum sc)
    gcongr
    · exact v.weight_pos
    · exact lt_of_le_of_ne (av v) ne
  have inSupp : (μ v).support ⊆ {q | f v q = c v} := by
    refine Measure.support_subset_of_isClosed
      (isClosed_eq (cont ht _ (lsupp us) _) continuous_const) ?_
    exact (integral_eq_iff_of_ae_le (fi v) (integrable_const (c v))
      (Filter.Eventually.of_forall (bd v))).mp (by rw [e]; simp)
  exact p.atCap ht us hu (Real.log_injOn_pos (p.bit_pos ht us _) (Real.rpow_pos_of_pos (by norm_num) _) (inSupp hp))

section Blocks

variable [Finite X] [Nonempty X] {L : Layout Plane X}
variable [Fintype I] {x : I → X → K}

omit ht [Finite X] [Nonempty X] [Fintype I] [NumberField K] in
private lemma decode [Nonempty I] (block : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition u L x) (a : u) :
    ∃ d : X → I, L.At a.val d ∧ ∀ i j, x i j ≠ 0 → d j = i :=
  OAI.NumberTheory.Transcendence.TensorRate.Reads.decode fun _ _ _ _ h g r => block a a.prop _ _ _ _ r h g

lemma project (us : u ⊆ s) (hu : u.Nonempty) (hL : L.supp ⊆ s) (block : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition u L x)
    (c : I → Prop) [DecidablePred c] :
    p.val.ρ L (∑ i : Subtype c, x i.val) ≤ p.val.ρ L (∑ i, x i) := by
  rcases isEmpty_or_nonempty I with hem|hne
  · simp
  obtain ⟨a,ha⟩ := hu
  obtain ⟨d,ld,read⟩ := decode block ⟨a,ha⟩
  -- Add a tag leg. Using computed tag = unchanged; constant true tag = projected.
  let r j := decide (c (d j))
  let y (jb : X × Bool) := if r jb.1 = jb.2 then (∑ i, x i) jb.1 else 0
  let N := L.prod (.atom a Bool)
  have hN : N.supp ⊆ s := supports_prod hL ((Layout.supp_atom ..).trans (by simpa using us ha))
  have ex : (∑ i, x i) = y ∘ (fun j => (j,r j)) := by ext; simp [y]
  have ey : (∑ i : Subtype c, x i.val) = y ∘ (fun j => (j,true)) := by
    ext j
    simp only [y,r,Function.comp_apply,decide_eq_true_eq,Finset.sum_apply]
    trans ∑ i, if c i then x i j else 0
    · rw [← Finset.sum_filter]
      symm; exact Finset.sum_subtype _ (by simp) _
    · rw [Finset.ite_sum_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : x i j = 0
      · simp [h]
      · rw [read i j h]
  rw [ey,ex,(p.trust ht).pull_eq hL hN
    (f := fun j => (j,r j)) ?_ (fun _ _ e => congrArg Prod.fst e) _ ?_]
  · exact (p.trust ht).pull_le hL hN (fun _ _ _ h => ⟨h,fun _ => rfl⟩)
      (fun _ _ e => congrArg Prod.fst e) _
  · rintro a j k h
    exact ⟨h,by rintro rfl; simp [r,ld j k h]⟩
  · rintro ⟨j,b⟩ n; exact ite_eq_right (fun h => n ⟨j,Prod.ext rfl h⟩)

omit ht [Finite X] [Nonempty X] [NumberField K] in
private lemma as_pad (hu : u.Nonempty) (hL : L.supp ⊆ u)
    (x : I → X → K) (z : X → K) : Padding u L x z := by
  intro e loc eq d ld read
  choose r hr using fun j => L.glue j (fun a => if ha : a ∈ u then e (d ⟨a,ha⟩ j) j else j)
  have tag j (a : u) : L.rel a.val (r j) (e (d a j) j) := by simpa [a.prop] using hr j a.val
  have out {a} (ha : a ∉ u) := L.rel_of_notMem (fun h => ha (hL h))
  let f (j : X) : X × (u → I) := (r j, fun a => d a j)
  have lf : L.Local (L.prod (sh u I)) f := by
    intro a j k rel
    refine ⟨?_, by rintro a rfl; exact ld a _ _ rel⟩
    by_cases ha : a ∉ u
    · exact out ha ..
    let b : u := ⟨a, not_not.mp ha⟩
    refine L.trans (tag j b) (L.trans ?_ (L.symm (tag k b)))
    rw [ld b j k rel]
    exact loc _ _ rel
  have inj : Function.Injective f := by
    intro j k g
    have rjk : r j = r k := congrArg Prod.fst g
    refine L.separate fun a => ?_
    by_cases ha : a ∉ u
    · exact out ha ..
    let b : u := ⟨a, not_not.mp ha⟩
    have db : d b j = d b k := congrFun (congrArg Prod.snd g) b
    refine ((loc (d b j)).rel_iff (e _).injective ..).mp (L.trans (L.symm (tag j b)) ?_)
    rw [rjk,db]
    exact tag k b
  have constant j i (h : ∀ a, d a j = i) : r j = e i j := by
    refine L.separate fun a => ?_
    by_cases ha : a ∈ u
    · simpa [h] using tag j ⟨a,ha⟩
    · exact out ha ..
  let a : u := hu.to_subtype.some
  have hit : ∑ i, x i = tmul z (shared u I K) ∘ f := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single (d a j)]
    · change _ = z (r j) * shared u I K (fun b => d b j)
      unfold shared
      split
      · rename_i hn
        rw [constant j (d a j) (fun b => hn b a),eq,mul_one]
      · rename_i hn
        rw [mul_zero]
        by_contra hc
        have D b := read b _ j hc
        exact hn fun b c => (D b).trans (D c).symm
    · exact fun i _ n => by_contra fun nz => n (read a i j nz).symm
    · simp
  refine ⟨f, tag, fun _ _ => rfl, lf, inj, hit, ?_⟩
  rintro ⟨k,g⟩ hn
  by_contra nz
  change z k * shared u I K g ≠ 0 at nz
  have cg : ∀ b c, g b = g c := by_contra fun n => right_ne_zero_of_mul nz (ite_eq_right n)
  let i := g a
  obtain ⟨j,rfl⟩ := (e i).surjective k
  have D b : d b j = i := read b i j (by rw [eq]; exact left_ne_zero_of_mul nz)
  exact hn ⟨j,Prod.ext (constant j i D) (funext fun b => (D b).trans (cg a b))⟩

/-- Blocks of the same isomorphism type give a label:
use injection into the standard block format times labels. -/
lemma blocks [Nonempty I] (us : u ⊆ s) (hu : u.Nonempty) (hL : L.supp ⊆ u)
    (block : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition u L x) (z : X → K)
    (h : ∀ i, ∃ e : Equiv.Perm X, L.Local L e ∧ ∀ j, x i j = z (e j)) :
    p.val.ρ L (∑ i, x i) = p.val.ρ L z * p.bit u I := by
  choose e loc eq using h
  choose d ld read using decode block
  obtain ⟨f, _, _, lf, inj, hit, blank⟩ := as_pad hu hL x z e loc eq d ld read
  have hLs : L.supp ⊆ s := hL.trans us
  rw [hit, bit, ← p.property.mul ht hLs (lsupp us)]
  exact (p.trust ht).pull_eq hLs (supports_prod hLs (lsupp us)) lf inj _ blank

end Blocks

end Ad

section Multinomial
variable [Fintype I]

private lemma slow (I : Type) [Fintype I] {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ n, x ^ n ≤ ∑ _ : I → Fin (n+1), y ^ n) : x ≤ y := by
  refine Profile.le_of_slow I hy zero_le_one fun n => ?_
  rw [one_mul,rpow_bits,mul_comm]
  simpa using h n

/-- Final squeeze. z are row prices, to compare with
y (price of sum) by coarse bounds. -/
private lemma combine {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    {y : ℝ} (hy : 0 ≤ y) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (z : ∀ n : ℕ, (I → Fin (n+1)) → ℝ)
    (hz : ∀ n a, 0 ≤ z n a)
    (vac : ∀ n a [IsEmpty {g // wordType g = a}], z n a = 0)
    (price : ∀ n (f : Fin n → I),
      z n (wordType f) = (∏ j, x (f j)) * (Fintype.card (Profile.fiber f) : ℝ) ^ w)
    (lo : ∀ n a, z n a ≤ y ^ n)
    (hi : ∀ n, (y ^ n) ^ b ≤ ∑ a, z n a ^ b) :
    OAI.NumberTheory.Transcendence.TensorRate.SoftEq w y x := by
  have upper {v : ℝ} (hn : 0 ≤ v) (h : ∀ n a, z n a ≤ v ^ n) : y ≤ v := by
    rw [← Real.rpow_le_rpow_iff hy hn hb]
    refine slow I (Real.rpow_nonneg hn _) (fun n => ?_)
    rw [Profile.pow_rpow_comm hy]
    exact (hi n).trans (Finset.sum_le_sum fun a _ => by
      rw [Profile.pow_rpow_comm hn]; exact Real.rpow_le_rpow (hz ..) (h ..) hb.le)
  rw [OAI.NumberTheory.Transcendence.TensorRate.SoftEq]
  split
  next hp =>
    let r := ∑ i, x i ^ w⁻¹
    have hr : 0 ≤ r := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (hx _) _)
    have hwp := inv_pos.mpr hp
    have pool n : r ^ n = ∑ a, z n a ^ w⁻¹ := by
      let p (g : Fin n → I) := ∏ j, x (g j) ^ w⁻¹
      calc
        _ = ∑ g, p g := by simpa using Fintype.prod_sum (fun (_ : Fin n) i => x i ^ w⁻¹)
        _ = _ := by
          rw [← Fintype.sum_fiberwise wordType p]
          refine Finset.sum_congr rfl fun a _ => ?_
          let T := {g // wordType g = a}
          rcases isEmpty_or_nonempty T with hem|hne
          · rw [Fintype.sum_empty, vac, Real.zero_rpow hwp.ne']
          -- each g individually gives price = multiplicity × p(g)
          have e (g : Fin n → I) :
              z n (wordType g) ^ w⁻¹ = (Fintype.card (Profile.fiber g) : ℝ) * p g := by
            rw [price, Real.mul_rpow (Finset.prod_nonneg (fun _ _ => hx _)) (by positivity),
                Real.rpow_rpow_inv (by positivity) hp.ne',mul_comm,
                ← Real.finsetProd_rpow _ _ (fun _ _ => hx _)]
          refine mul_left_cancel₀ (by positivity : (Fintype.card T : ℝ) ≠ 0) ?_
          rw [Finset.mul_sum,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
          refine Finset.sum_congr rfl fun g _ => ?_
          simpa only [Profile.fiber,g.property,Finset.card_univ,T] using (e g).symm
    refine le_antisymm ?_ (slow I (Real.rpow_nonneg hy _) fun n => ?_)
    · rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hy _) hr hp,
        Real.rpow_inv_rpow hy hp.ne']
      apply upper (Real.rpow_nonneg hr _)
      intro n a
      rw [Profile.pow_rpow_comm hr,pool]
      conv_lhs => rw [← Real.rpow_inv_rpow (hz n a) hp.ne']
      exact Real.rpow_le_rpow (Real.rpow_nonneg (hz n a) _) (Finset.single_le_sum
        (fun a _ => Real.rpow_nonneg (hz n a) _) (Finset.mem_univ _)) hp.le
    · rw [pool]
      exact Finset.sum_le_sum fun a _ => by
        rw [Profile.pow_rpow_comm hy]
        exact Real.rpow_le_rpow (hz n a) (lo n a) hwp.le
  next hn =>
    simp only [le_antisymm (not_lt.mp hn) hw, Real.rpow_zero, mul_one] at price
    intro v
    refine ⟨fun h => ⟨hy.trans h, fun i => le_trans ?_ h⟩, fun h => upper h.1 fun n a => ?_⟩
    · simpa [price] using lo 1 (wordType (fun _ => i))
    rcases isEmpty_or_nonempty {g // wordType g = a} with hem|⟨⟨f,rfl⟩⟩
    · rw [vac]; exact pow_nonneg h.1 n
    · rw [price]
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => hx (f j)) (fun _ _ => h.2 _)

end Multinomial

private lemma shapes (F : Type) [Field F] : Shapes F where
  expand x n := by ext; simp [strand, Fintype.prod_sum]
  align {I X} L x {n} {f g} h := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq h
    refine ⟨Equiv.arrowCongr e.symm (Equiv.refl _), ⟨e, he, fun _ => rfl⟩,
      (fun _ _ _ h j => h _), fun i => ?_⟩
    symm
    change (∏ j, x (f j) (i (e j))) = ∏ j, x (g j) (i j)
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  padding hu hL := Ad.as_pad hu hL

section
variable {L : Layout Plane X} {x : I → X → K}

omit [NumberField K] in
private lemma blocksWord (B : ConicProfile K) (block : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition u L x) (n : ℕ) :
    OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition u (L.pow n) (strand x) := by
  -- Reuse word lemmas over the core
  let y i := send B ∘ x i
  have image (f : Fin n → I) : LocalPrice.word y f = send B ∘ strand x f := (comp_tpi ..).symm
  have h : LocalPrice.Apart u L y := by simpa [y,LocalPrice.Apart,OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition] using block
  have h' := h.word n
  rw [funext image] at h'
  simpa only [LocalPrice.Apart, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition, Function.comp_apply, ne_eq, map_eq_zero] using h'

private lemma Ad.as_sandwich [Fintype I] [Finite X] [Nonempty X]
    (p : Ad B v t s) (ht : 0 < t)
    (us : u ⊆ s) (hu : u.Nonempty) (hL : L.supp ⊆ u) (block : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition u L x) (n : ℕ) :
    Sandwich B v t p L x n := by
  have hLs : L.supp ⊆ s := hL.trans us
  dsimp only [Sandwich]
  rw [← p.property.pow L hLs, (shapes K).expand]
  constructor
  · intro a
    exact p.project ht us hu ((L.supp_pow n).trans hLs) (blocksWord B block n) _
  · rw [← Fintype.sum_fiberwise wordType]
    exact p.property.adds (L.pow n) ((L.supp_pow n).trans hLs) _
end

public theorem Tub.reorder : Reorder := by
  refine ⟨shapes, ?_⟩
  intro K _ _ B v t ht s u us hu p I X _ _ _ L hL x block
  exact p.as_sandwich ht us hu hL block

lemma Ad.direct (p : Ad B v t s) (ht : 0 < t)
    (hc : ∀ u ⊆ s, u.Nonempty → AtCap B v t u p.val) :
    Direct v t s p.val := by
  intro u us hu I X _ _ _ L hL x block
  have hLs : L.supp ⊆ s := hL.trans us
  refine combine (width_nn ht) (inv_pos.mpr (span_pos ht s)) (p.property.nn ..)
    (fun _ => p.property.nn ..) (fun n a => p.val.ρ (L.pow n) (strandSum x a))
    (fun _ _ => p.property.nn ..)
    (fun n a _ => by simp [strandSum, p.property.zero]) ?_ ?_ ?_
  · intro n f
    have : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
    unfold strandSum
    rw [p.blocks ht us hu ((L.supp_pow n).trans hL) ?_ (strand x f) ?_, Ad.bit,
      hc u us hu, labelCap _ _ _ _ hu]
    · exact congrArg (· * _) (p.property.prod (fun _ : Fin n => L) (fun _ => hLs) _)
    · exact fun _ ha _ _ _ _ r h g => Subtype.ext (blocksWord B block n _ ha _ _ _ _ r h g)
    · rintro ⟨g,hg⟩
      obtain ⟨e, _, loc, h⟩ := (shapes K).align L x hg.symm
      exact ⟨e, loc, h⟩
  · exact fun n => (p.as_sandwich ht us hu hL block n).1
  · exact fun n => (p.as_sandwich ht us hu hL block n).2

public lemma Quote.direct_of_labels (ht : 0 < t)
    {q : Slip K} (h : Quote B v t q)
    (bits : ∀ u : Finset Plane, u.Nonempty →
      q.ρ (sh u (Fin 2)) (shared _ _ K) = (2 : ℝ) ^ (width u + shiftRate v t))
    (s : Finset Plane) :
    Direct v t s q := by
  let p : Ad B v t s := ⟨_, h.cut s⟩
  have hc : ∀ u ⊆ s, u.Nonempty → AtCap B v t u p.val := by
    intro u us hu
    apply p.atCap ht us hu
    simpa [p, Ad.bit, Slip.cut_ρ, Ad.lsupp us] using bits u hu
  intro u us hu I X _ _ _ L hL x hx
  simpa [p, Slip.cut_ρ, hL.trans (Finset.coe_subset.mpr us)] using
    p.direct ht hc u us hu L hL x hx

public theorem strike : Forcing := by
  intro K _ _ _ B t ht s μ _
  refine ⟨fun _ _ _ _ => Ad.eval_int ht (μ _), fun v p hp => ?_⟩
  exact ⟨fun _ => p.force ht μ hp, fun h => p.direct ht
    (fun u us hu => p.force ht μ hp us hu (h u us hu))⟩

/-- Reuse Profile.sum and triangle inequality.
In `soft` cf. `pool` in Glass.flake. -/
public theorem Tub.groupBound : GroupBound := by
  intro K _ _ B v t ht s I X _ _ _ L hL x n
  have same {f g : Fin n → I} (h : wordType f = wordType g) :
      B.ρ (L.pow n) (strand x f) = B.ρ (L.pow n) (strand x g) ∧
      F v (strand x f) = F v (strand x g) := by
    obtain ⟨e, _, loc, eq⟩ := (shapes K).align L x h
    rw [show strand x g = strand x f ∘ e from funext eq, cold_equiv B e loc, F_equiv]
    exact ⟨rfl, rfl⟩
  refine ⟨same, ?_, ?_, ?_⟩
  · intro f
    let T := Profile.fiber f
    have : Nonempty T := ⟨⟨f, rfl⟩⟩
    let y (g : T) := strand x g.val
    obtain ⟨g,h⟩ := B.z.sum ((L.supp_pow n).trans hL) (fun i => B.incl ∘ y i)
    rw [← comp_sum, B.tight.overhead, mul_comm (width s), Real.rpow_mul (by positivity),
      rpow_bits] at h
    replace h : B.ρ (L.pow n) (∑ i, y i) ≤
        B.ρ (L.pow n) (strand x f) * (Fintype.card T : ℝ) ^ width s := by
      rw [← (same g.property).1]
      exact h
    have d : F v (∑ i, y i) ≤ Fintype.card T * F v (strand x f) := by
      refine (F_sum ..).trans ?_
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ => (same i.property).2.le
    refine (mul_le_mul h (Real.rpow_le_rpow (F_nn ..) d ht.le)
      (Real.rpow_nonneg (F_nn ..) _)
      (mul_nonneg (B.nn ..) (by positivity))).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (F_nn ..), Real.rpow_add (by positivity), cap]
    ring
  · have h (f : Fin n → I) :
        cap B v t (L.pow n) (strand x f) = ∏ j, cap B v t L (x (f j)) := by
      unfold cap strand Layout.pow
      rw [cold_prod, F_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => F_nn ..),
        Finset.prod_mul_distrib]
    intro w
    simp_rw [h, ← Real.finsetProd_rpow _ _ (fun _ _ => cap_nn ..)]
    rw [← Fintype.prod_sum (fun (_ : Fin n) i => cap B v t L (x i) ^ w⁻¹)]
    simp
  · intro f w
    rw [← Fintype.sum_fiberwise wordType (fun g : Fin n → I =>
      cap B v t (L.pow n) (strand x g) ^ w⁻¹)]
    refine le_trans ?_ (Finset.single_le_sum
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (cap_nn ..) _))
      (Finset.mem_univ (wordType f)))
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨h,d⟩ := same g.property
    rw [cap, cap, h, d]

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
