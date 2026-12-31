module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.JetLiftProof
import OAI.NumberTheory.Langlands.TeichMul

/-!
# Ordinary coefficient distances and jet agreement

On a pole ball we can compare

* differences of Witt vectors measured in the meromorphic norm (jet depth)
* and differences of individual Witt coefficients.

There is loss proportional to the pole bound. There may also be loss of a
factor `p^m` because the two distances weight coefficients differently.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt

namespace Osc

open ArithmeticGeometry.Langlands

variable {G : Ground} {F : FieldOver G} {Q : Osc F} {m : ℕ∞} {δ r : ℝ}
variable {x y : Q.MerJet m}

/-- Distance via coefficient functions. -/
def JetClose (Q : Osc F) {m} (x y : Q.MerJet m) (δ : ℝ) : Prop :=
  ∀ i hi, ‖x.coeff i hi - y.coeff i hi‖ ≤ Real.exp (-δ)

lemma JetClose.mono (h : Q.JetClose x y δ) (le : r ≤ δ) : Q.JetClose x y r :=
  fun i hi => (h i hi).trans (Real.exp_le_exp.mpr (neg_le_neg le))

lemma JetDeep.mono (h : Q.JetDeep x δ) (le : r ≤ δ) : Q.JetDeep x r :=
  fun i hi => (h i hi).trans (Real.exp_le_exp.mpr (by gcongr))

lemma JetDeep.close (h : Q.JetDeep x δ) (hδ : 0 ≤ δ) : Q.JetClose x 0 δ := by
  intro i hi
  rw [JetRing.coeff_zero,sub_zero]
  refine (h i hi).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_mul]
  exact neg_le_neg (le_mul_of_one_le_right hδ
    (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le)))

lemma JetDeep.add (hx : Q.JetDeep x δ) (hy : Q.JetDeep y δ) : Q.JetDeep (x+y) δ := by
  rw [jetDeep_iff] at *
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u+v,(IsUltrametricDist.norm_add_le_max ..).trans (max_le hu hv),map_add ..⟩

lemma JetDeep.neg (hx : Q.JetDeep x δ) : Q.JetDeep (-x) δ := by
  rw [jetDeep_iff] at *
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨-u,by simpa,map_neg ..⟩

lemma JetClose.deep_right (h : Q.JetClose y x δ)
    (hx : Q.JetDeep x 0) (hδ : 0 ≤ δ) : Q.JetDeep y 0 := by
  intro i hi
  rw [← sub_add_cancel (y.coeff i hi) (x.coeff i hi)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (hx ..))
  exact (h i hi).trans (Real.exp_le_exp.mpr (by simp; exact hδ))

private def fuzz (Q : Osc F) (δ : ℝ) : Ideal Q.ball where
  carrier := {x | ‖x‖ ≤ Real.exp (-δ)}
  zero_mem' := by simp; exact (Real.exp_pos _).le
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  smul_mem' x _ hy := (norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) x.2).trans hy)

abbrev ballJet (Q : Osc F) (m) : JetRing G.p m Q.ball →+* Q.MerJet m :=
  JetRing.map (unitBall Q.B).subtype

lemma jetDeep_zero_iff :
    Q.JetDeep x 0 ↔ ∃ u, Q.ballJet m u = x := by
  constructor
  · intro hx
    refine ⟨JetRing.mk _ (fun i hi => ⟨x.coeff i hi,?_⟩),?_⟩
    · change ‖x.coeff i hi‖ ≤ 1; simpa using hx i hi
    · ext; simp [ballJet]
  · rintro ⟨u,rfl⟩ i hi
    rw [ballJet, JetRing.coeff_map, neg_zero, zero_mul, Real.exp_zero]
    exact (u.coeff i hi).2

private lemma ballJet_close_iff (u v : JetRing G.p m Q.ball) :
    Q.JetClose (Q.ballJet m u) (Q.ballJet m v) δ ↔
      JetRing.map (Ideal.Quotient.mk (fuzz Q δ)) u =
      JetRing.map (Ideal.Quotient.mk (fuzz Q δ)) v := by
  unfold ballJet JetClose
  simp only [JetRing.coeff_map]
  constructor
  · intro h
    apply JetRing.ext; intro i hi
    rw [JetRing.coeff_map,JetRing.coeff_map,Ideal.Quotient.eq]
    exact h i hi
  · intro h i hi
    have := congrArg (JetRing.coeff · i hi) h
    rw [JetRing.coeff_map,JetRing.coeff_map,Ideal.Quotient.eq] at this
    exact this

private lemma close_sub_aux (hx : Q.JetDeep x 0) (hy : Q.JetDeep y 0) :
    Q.JetClose y x δ ↔ Q.JetClose (y-x) 0 δ := by
  obtain ⟨u,rfl⟩ := jetDeep_zero_iff.mp hx
  obtain ⟨v,rfl⟩ := jetDeep_zero_iff.mp hy
  rw [ballJet_close_iff, ← map_sub, ← map_zero (Q.ballJet m), ballJet_close_iff,
    map_sub,map_zero,sub_eq_zero]

lemma jetClose_sub (hx : Q.JetDeep x 0) (hδ : 0 ≤ δ) :
    Q.JetClose y x δ ↔ Q.JetClose (y-x) 0 δ := by
  constructor
  · intro h; exact (close_sub_aux hx (h.deep_right hx hδ)).mp h
  · intro h
    have := h.deep_right (jetDeep_zero_iff.mpr ⟨0,map_zero _⟩) hδ
    exact (close_sub_aux hx (by simpa using this.add hx)).mpr h

section

variable {t : ℝ} {a : F.K}

private def zz (Q : Osc F) (m) (a : F.K) : Q.MerJet m :=
  JetRing.of (WittVector.teichmuller G.p (algebraMap F.K Q.B a))

private lemma zz_coeff (a : F.K) (x : Q.MerJet m) (i hi) :
    (zz Q m a * x).coeff i hi = a ^ G.p^i • x.coeff i hi := by
  obtain ⟨x,rfl⟩ := JetRing.of_surjective x
  rw [zz,← map_mul,JetRing.coeff_of,JetRing.coeff_of,WittVector.coeff_teichmuller_mul,
    Algebra.smul_def,map_pow]

/-- Weighted coefficient distance after scaling to the unit ball. -/
private def sc (x y : Q.MerJet m) (r δ : ℝ) : Prop :=
  ∀ i hi, ‖y.coeff i hi - x.coeff i hi‖ ≤ Real.exp (-δ + r * G.p^i)

private lemma zz_close (ha : ‖a‖ = Real.exp (-t)) :
    Q.JetClose (zz Q m a * y) (zz Q m a * x) δ ↔ sc x y t δ := by
  unfold JetClose sc
  apply forall₂_congr; intro i hi
  rw [zz_coeff,zz_coeff, ← smul_sub,norm_smul,norm_pow,ha,
    ← Real.exp_nat_mul, Nat.cast_pow,mul_neg,mul_comm _ t,
    Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_add,add_comm]

private lemma zz_deep (ha : ‖a‖ = Real.exp (-t)) (hx : Q.JetDeep x (-t)) :
    Q.JetDeep (zz Q m a * x) 0 := by
  have : Q.JetClose (zz Q m a * x) (zz Q m a * 0) 0 :=
    (zz_close ha).mpr (fun i hi => by simpa using hx i hi)
  rw [mul_zero] at this
  exact fun i hi => by simpa using this i hi

private lemma sc_mono (h : sc x y r δ) (le : r ≤ t) : sc x y t δ :=
  fun i hi => (h i hi).trans (Real.exp_le_exp.mpr (by gcongr))

open Filter Topology

private lemma sc_of (h : ∀ t, r < t → sc x y t δ) : sc x y r δ := by
  intro i hi
  have ht : Tendsto (fun t : ℝ => Real.exp (-δ + t * G.p^i)) (𝓝[>] r) _ :=
    (tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
      tendsto_const_nhds)).rexp
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall (fun t ht => h t ht i hi))

private lemma depth_between (F : FieldOver G) (le : r < t) :
    ∃ s, r < s ∧ s < t ∧ ∃ a : F.K, ‖a‖ = Real.exp (-s) := by
  have hp : 1 < (G.p : ℝ) := Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)
  have h := Real.log_pos hp
  obtain ⟨q,hr,ht⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right h).mpr le)
  exact ⟨_, (div_lt_iff₀ h).mp hr, (lt_div_iff₀ h).mp ht, F.scale q, by
    rw [F.norm_scale,pRad,Real.rpow_def_of_pos (by linarith),mul_neg,mul_comm]⟩

private lemma sc_sub (hx : Q.JetDeep x (-r)) (hδ : 0 ≤ δ) :
    sc x y r δ ↔ sc 0 (y-x) r δ := by
  have main (s : ℝ) (hs : r < s) (a : F.K) (ha : ‖a‖ = Real.exp (-s)) :
      sc x y s δ ↔ sc 0 (y-x) s δ := by
    rw [← zz_close ha, ← zz_close ha, mul_zero,mul_sub]
    exact jetClose_sub (zz_deep ha (hx.mono (neg_le_neg hs.le))) hδ
  constructor <;> intro h <;> apply sc_of <;> intro t ht <;>
    obtain ⟨s,hrs,hst,a,ha⟩ := depth_between F ht
  · exact sc_mono ((main s hrs a ha).mp (sc_mono h hrs.le)) hst.le
  · exact sc_mono ((main s hrs a ha).mpr (sc_mono h hrs.le)) hst.le

private lemma sc_close (h : Q.JetClose y x δ) (hr : 0 ≤ r) : sc x y r δ :=
  sc_mono (fun i hi => by simpa using h i hi) hr

end

lemma JetClose.deep {ℓ : ℕ} {x y : Q.MerJet ℓ}
    (h : Q.JetClose y x δ) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hx : Q.JetDeep x (-r)) :
    Q.JetDeep (y-x) (δ / G.p^ℓ - r) := by
  intro i hi
  have hs := (sc_sub hx hδ).mp (sc_close h hr) i hi
  rw [JetRing.coeff_zero,sub_zero] at hs
  apply hs.trans
  have hp : 1 ≤ (G.p : ℝ) := Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le
  have hp' : 0 < (G.p : ℝ) ^ ℓ := pow_pos (by linarith) _
  have : δ / G.p^ℓ * G.p^i ≤ δ :=
    calc _ ≤ δ / G.p^ℓ * G.p^ℓ :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hp (ENat.natCast_lt_natCast.mp hi).le) (by positivity)
         _ = _ := div_mul_cancel₀ _ hp'.ne'
  exact Real.exp_le_exp.mpr (by linarith)

lemma JetDeep.close_of_sub {ℓ : ℕ} {x y : Q.MerJet ℓ}
    (h : Q.JetDeep (y-x) δ) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hx : Q.JetDeep x (-r)) :
    Q.JetClose y x (δ - r * G.p^ℓ) := by
  intro i hi
  refine ((sc_sub hx hδ).mpr (sc_close (h.close hδ) hr) i hi).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_sub, sub_eq_add_neg,add_comm]
  gcongr
  · exact Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le
  · exact (ENat.natCast_lt_natCast.mp hi).le

lemma jetDeep_mer {x : Q.WB} (h : ‖x‖ ≤ Real.exp (-δ)) :
    Q.JetDeep (Q.toMerJet m x) δ :=
  jetDeep_iff.mpr ⟨x,h,rfl⟩

lemma jetDeep_pole {x : Q.WB} (h : ‖x‖ ≤ Real.exp r) :
    Q.JetDeep (Q.toMerJet m x) (-r) :=
  jetDeep_mer (by simpa)

end Osc
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
