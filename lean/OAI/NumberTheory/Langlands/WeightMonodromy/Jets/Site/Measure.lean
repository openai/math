module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Brake
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Ports charged by phase width

Through a short temperature slab, the cost in port width for a master
is phase cost plus vertical width plus a linear error in temperature.
Compute with local digit budgets separately on each row. They are invariant
around the Frobenius cycle, so use an ideal for their common place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Site

open ArithmeticGeometry.Langlands

open _root_.NumberField Mesh Thick Filter Topology

variable {q : Nat.Primes} [Fact q.val.Prime] {K : GField} (w : Site K q)

lemma source_eq (r : w.Row) : r.source = r.rep⁻¹ • w.place := by
  simpa using w.place.source_row r.rep

lemma norm_source (r : w.Row) (a : K) :
    ‖w.bend r a‖ = r.source.toPlace.abv a := by
  change ‖w.emb (r.rep a)‖ = _
  rw [w.norm,w.source_eq]
  exact (Place.abv_smul r.rep⁻¹ w.place.toPlace a).symm

lemma log_source (r : w.Row) :
    Real.log (Ideal.absNorm r.source.asIdeal) = w.P.f * L q := by
  change Real.log (r.source.q : ℝ) = _
  rw [← FinPlace.q_pow_inertiaDeg (K:=ℚ) rfl,FinPlace.q_rat,FinPlace.p_restrict,
    r.p_source,w.over,w.source_eq,FinPlace.inertiaDeg_smul,Nat.cast_pow,Real.log_pow]
  rfl


lemma source_bound (r : w.Row) (n : ℕ) (a : 𝓞 K)
    (ha : a ∈ r.source.asIdeal ^ n) : ‖w.bend r a‖ ≤ pRad q (n / (w.P.e:ℝ)) := by
  induction n generalizing a with
  | zero => simpa [w.norm_source] using r.source.abv_int_le_one a
  | succ n ih =>
    rw [pow_succ] at ha
    change a ∈ (r.source.asIdeal ^ n) • r.source.asIdeal at ha
    refine Submodule.smul_induction_on
      (p := fun z : 𝓞 K => ‖w.bend r z‖ ≤ pRad q ((n+1:ℕ) / (w.P.e:ℝ))) ha ?_ ?_
    · intro x hx y hy
      obtain ⟨π,hπ⟩ := w.uniform r
      change ‖w.bend r (↑x * ↑y)‖ ≤ _
      rw [map_mul,norm_mul,Nat.cast_add,Nat.cast_one,
        add_div,pRad_add,← hπ.norm]
      apply mul_le_mul (ih x hx) (hπ.maximal y ?_) (norm_nonneg _) (pRad_pos _ _).le
      rwa [w.norm_source,r.source.abv_int_lt_one_iff]
    · intro x y hx hy
      change ‖w.bend r (↑x + ↑y)‖ ≤ _
      rw [map_add]
      exact le_trans (IsUltrametricDist.norm_add_le_max ..) (max_le hx hy)

/-- Make the ideal for orbitwise digit budgets. -/
lemma ideal (n : w.Row → ℕ) (hn : ∀ r r', w.P.Rel r r' → n r = n r') :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧
      (∀ a ∈ I, ∀ r, ‖w.bend r a‖ ≤ pRad q (n r / (w.P.e:ℝ))) ∧
      logCard (𝓞 K ⧸ I) = ∑' r, n r * L q := by
  classical
  let := Fintype.ofFinite w.Row
  let S := Finset.univ.image (fun r : w.Row => r.source)
  have mem (r : w.Row) : r.source ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ r)
  let N := Function.extend (fun r : w.Row => r.source) n (fun _ => 0)
  have ns (r : w.Row) : N r.source = n r := by
    have h : Function.FactorsThrough n (fun r : w.Row => r.source) :=
      fun r r' e => hn _ _ ((r.source_eq_iff r').mp e)
    exact h.extend_apply _ r
  refine ⟨∏ v ∈ S, v.asIdeal ^ N v,
    Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ v.ne_bot), ?_, ?_⟩
  · intro a ha r
    apply w.source_bound
    rw [← ns r]
    exact (Ideal.prod_le_inf.trans (Finset.inf_le (mem r))) ha
  · change Real.log (Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ N v)) = _
    rw [map_prod,Nat.cast_prod,Real.log_prod,tsum_fintype,
      ← Finset.sum_fiberwise_of_maps_to (fun r _ => mem r) (fun r => n r * L q)]
    · apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨r,-,rfl⟩ := Finset.mem_image.mp hv
      have card : (Finset.univ.filter (fun s : w.Row => s.source = r.source)).card =
          w.P.f := by
        have e := w.place.card_source r.p_source
        rwa [Nat.card_eq_fintype_card,Fintype.card_subtype] at e
      rw [map_pow,Nat.cast_pow,Real.log_pow,w.log_source,
        Finset.sum_congr rfl (g := fun _ => (N r.source:ℝ) * L q),
        Finset.sum_const,card,nsmul_eq_mul,mul_left_comm]
      intro s hs
      rw [← ns s,(Finset.mem_filter.mp hs).2]
    · intro v hv
      rw [Nat.cast_ne_zero,Ne,Ideal.absNorm_eq_zero_iff]
      exact pow_ne_zero _ v.ne_bot

variable (x : StepProfile K.G)

/-- Coefficient charging extra temperature. -/
def toll := w.fee * 2 / w.basePay x

lemma toll_pos : 0 < w.toll x := div_pos (mul_pos w.fee_pos (by norm_num)) (w.pay_pos x)

lemma margin_width (d t : ℝ) :
    (∑' r, w.margin x d t r) * L q =
      K.d * (w.P.cost x + d + w.toll x * t) := by
  let := Fintype.ofFinite w.Row
  have card : K.d = Fintype.card w.Row * w.P.e :=
    K.card_G.symm.trans (w.valid.card.trans (by rw [Nat.card_eq_fintype_card]))
  have eq : (K.d:ℝ) * w.P.cost x = (∑ r, w.P.peak x r) * L q := by
    rw [PhaseData.cost,tsum_fintype,K.card_G,mul_div_cancel₀ _ (by exact_mod_cast K.d_pos.ne'),w.log]
  rw [mul_add,mul_add,eq,card,Nat.cast_mul,tsum_fintype]
  simp only [margin,loadBound,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ]
  unfold toll
  rw [show L q = w.fee * w.P.e from (div_mul_cancel₀ _ w.e_pos.ne').symm]
  have hp := w.fee_pos
  have hb := w.pay_pos x
  field_simp

/-- The port for shape and temperature; property needed at each finite index. -/
def Holds (d t : ℝ) (b : Port K) (j : ℕ) : Prop :=
  ∀ a ∈ b.ideal j, ∀ r, ‖w.bend r a‖ ≤ pRad q (w.chunks x d t j r / (w.P.e:ℝ))
lemma port {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    ∃ b : Port K, (∀ j, w.Holds x d t b j) ∧
      b.width = w.P.cost x + d + w.toll x * t := by
  let := Fintype.ofFinite w.Row
  have pos (r) : 0 ≤ w.margin x d t r :=
    add_nonneg (add_nonneg (w.P.peak_nonneg ..) (div_nonneg hd w.fee_pos.le))
      (div_nonneg (by positivity) (w.pay_pos x).le)
  choose I hI h hlog using fun j => w.ideal (w.chunks x d t j) (by
    intro r r' e
    unfold chunks margin loadBound
    rw [w.P.peak_rel w.valid.L_pos x e])
  have lim : Tendsto (fun j => logCard (𝓞 K ⧸ I j) / N j) U.f
      (𝓝 (K.d * (w.P.cost x + d + w.toll x * t))) := by
    rw [← w.margin_width,tsum_fintype]
    refine ((tendsto_finsetSum Finset.univ (fun r _ => tendsto_steps (pos r))).mul_const
      (L q)).congr' (.of_forall fun j => ?_)
    dsimp only
    rw [hlog j,tsum_fintype,← Finset.sum_mul,← Finset.sum_div,div_mul_eq_mul_div]
    rfl
  refine ⟨⟨I,hI,LabScale.regular_of_tendsto lim⟩,h,?_⟩
  exact (congrArg (· / (K.d:ℝ)) lim.limUnder_eq).trans
    (mul_div_cancel_left₀ _ (by exact_mod_cast K.d_pos.ne'))

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Site
