module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Residues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Absolute convergence and positivity of the singular series

Consider the equation `∑ i, c i * y i = 0` for an admissible
coefficient triple `c`. We will sample rough `y i` (prime factors
restricted to be large). Thus each `y i` is in a unit residue class
modulo every small modulus.

Here we study the contribution at torsion frequencies in the model
of uniform distribution over unit classes. Namely we use terms
`contact c ξ`: a product of three Ramanujan sums. We show summability
and that the sum is positive by a standard local analysis.

We start with a general counting formula (also used later).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]


/-- Characteristic function on the frequency torus. -/
def cf (μ : Law (𝓞 F)) (ξ : Freq F) : ℂ := μ.avg (wave ξ)

@[simp] theorem cf_zero (μ : Law (𝓞 F)) : cf μ 0 = 1 := by
  rw [cf,funext wave_zero_left,Law.avg_const]

theorem norm_cf (μ : Law (𝓞 F)) (ξ : Freq F) : ‖cf μ ξ‖ ≤ 1 :=
  μ.norm_avg_le fun _ _ => (norm_wave ..).le

variable {m n : ℕ}

theorem mesh_count {ι : Type*} [Fintype ι] (hn : 0 < n) (c : ι → 𝓞 F) (μ : ι → Law (𝓞 F)) :
    ∑ ξ ∈ mesh F n, ∏ i, cf (μ i) (pull (c i) ξ) =
      (n:ℂ)^dim F * (Law.pi μ).prob (fun x => (n:𝓞 F) ∣ ∑ i, c i * x i) := by
  classical
  calc
    _ = (Law.pi μ).avg (fun x => ∑ ξ ∈ mesh F n, wave ξ (∑ i, c i * x i)) := by
      rw [Law.avg_sum]
      refine sum_congr rfl fun ξ _ => ?_
      unfold cf
      rw [← Law.pi_avg_prod μ (fun i => wave (pull (c i) ξ))]
      exact Law.avg_congr fun _ _ => by simp only [wave_sum,wave_pull]
    _ = _ := by
      rw [Law.prob_eq,Law.ofReal_avg, ← Law.avg_const_mul]
      refine Law.avg_congr fun x _ => ?_
      rw [orthogonality hn]
      split <;> simp

def contact (c : Row → 𝓞 F) (ξ : Freq F) : ℂ :=
  if 0 < addOrderOf ξ then ∏ i, ram (pull (c i) ξ) else 0

variable {c : Row → 𝓞 F} {ξ η : Freq F}

theorem contact_eq (c : Row → 𝓞 F) (h : 0 < addOrderOf ξ) :
    contact c ξ = ∏ i, ram (pull (c i) ξ) :=
  ite_eq_left h

theorem contact_killed (c : Row → 𝓞 F) (hn : 0 < n) (h : n • ξ = 0) :
    contact c ξ = ∏ i, ram (pull (c i) ξ) :=
  contact_eq c (Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero h) hn)

@[simp] theorem contact_zero (c : Row → 𝓞 F) : contact c 0 = 1 := by simp [contact]

theorem contact_add (c : Row → 𝓞 F) (hm : 0 < m) (hn : 0 < n)
    (h : m.Coprime n) (hξ : m • ξ = 0) (hη : n • η = 0) :
    contact c (ξ + η) = contact c ξ * contact c η := by
  rw [contact_killed _ (mul_pos hm hn),contact_killed _ hm hξ,contact_killed _ hn hη,
    ← prod_mul_distrib]
  · exact prod_congr rfl fun i _ => by
      rw [map_add, ram_add hm hn h (killed_pull (c i) hξ) (killed_pull (c i) hη)]
  · rw [smul_add,mul_smul,smul_comm m n,hξ,mul_smul,hη]; simp

theorem contact_support (hc : Admissible c) (hne : contact c ξ ≠ 0) :
    ∀ᶠ s in atTop, ξ ∈ mesh F (wheel s) := by
  rw [contact] at hne
  split at hne
  swap
  · contradiction
  rename_i hn
  obtain ⟨s,hs⟩ := wheel_radical (addOrderOf ξ)
  have h i : pull (c i) (wheel s • ξ) = 0 := by
    rw [map_nsmul]
    exact ram_support hn (killed_pull _ (addOrderOf_nsmul_eq_zero _))
      (wheel_pos s) hs (prod_ne_zero_iff.mp hne i (mem_univ _))
  have hk := kernel_zero (hc.cop (show (0:Row) ≠ 1 from zero_ne_one)) (h 0) (h 1)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [mem_mesh (wheel_pos t)]
  obtain ⟨a,e⟩ := wheel_mono ht
  rw [e,mul_comm,mul_smul,hk,smul_zero]

private theorem contact_wheel {R : Type} [CommSemiring R] (L : ℂ →* R)
    (c : Row → 𝓞 F) (s) :
    ∑ ξ ∈ mesh F (wheel s), L (contact c ξ) =
      ∏ p ∈ s, ∑ ξ ∈ mesh F p.val, L (contact c ξ) := by
  refine wheel_mul (fun n => ∑ ξ ∈ mesh F n, L (contact c ξ)) ?_ ?_ _
  · rw [sum_eq_single_of_mem 0 (zero_mem_mesh Nat.one_pos),contact_zero,map_one]
    intro ξ hξ hne
    exact (hne (by simpa using (mem_mesh Nat.one_pos).mp hξ)).elim
  · intro m n hm hn h
    rw [mesh_crt hm hn h,sum_mul_sum]
    exact sum_congr rfl fun _ hξ => sum_congr rfl fun _ hη => by
      rw [contact_add c hm hn h ((mem_mesh hm).mp hξ) ((mem_mesh hn).mp hη),map_mul]

private theorem unit_solution (hc : Admissible c) (hn : 0 < n) :
    ∃ x : Row → 𝓞 F, (∀ i, x i ∈ (unitLaw F n).supp) ∧
      (n:𝓞 F) ∣ ∑ i, c i * x i := by
  let I := Ideal.span {(n:𝓞 F)}
  let φ := Ideal.Quotient.mk I
  have hker x : φ x = 0 ↔ (n:𝓞 F) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hs : Function.Surjective (fun x : reps F n => φ x.val) := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨⟨_,residue_mem hn x⟩,show φ (residue n x) = φ x from sub_eq_zero.mp ?_⟩
    rw [← map_sub,hker]
    exact residue_dvd ..
  have := Finite.of_surjective _ hs
  obtain ⟨u,hu,e⟩ := hc.sol φ
  choose x hx using fun i => hs (u i)
  change ∀ i, φ (x i).val = u i at hx
  refine ⟨fun i => (x i).val, fun i => (supp_unitLaw hn).mpr ⟨(x i).property,?_⟩,
    by simp only [← hker,map_sum,map_mul,hx,e]⟩
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (hu i)
  obtain ⟨y,hy⟩ := hs v
  change φ y.val = v at hy
  obtain ⟨b,hb⟩ := (hker (1 - (x i).val*y.val)).mp
    (by rw [map_sub,map_one,map_mul,hx,hy,hv,sub_self])
  exact ⟨y.val,b,by linear_combination - hb⟩

def localDensity (c : Row → 𝓞 F) (n : ℕ) : ℝ :=
  (n:ℝ)^dim F * (Law.pi (fun _ => unitLaw F n)).prob
    (fun x => (n:𝓞 F) ∣ ∑ i, c i * x i)

theorem localDensity_pos (hc : Admissible c) (hn : 0 < n) :
    0 < localDensity c n := by
  refine mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) ?_
  simpa only [Law.prob_pos, Law.mem_supp_pi] using unit_solution hc hn

theorem contact_sum (c : Row → 𝓞 F) (hn : 0 < n) :
    ∑ ξ ∈ mesh F n, contact c ξ = localDensity c n := by
  rw [localDensity,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    ← mesh_count hn]
  refine sum_congr rfl fun ξ hξ => ?_
  replace hξ := (mem_mesh hn).mp hξ
  rw [contact_killed c hn hξ]
  exact prod_congr rfl fun i _ => ram_eq hn (killed_pull (c i) hξ)

/-! ## Local bounds and summability -/

open Classical in
def offSum (c : Row → 𝓞 F) (n : ℕ) := ∑ ξ ∈ (mesh F n).erase 0, ‖contact c ξ‖

theorem off_nonneg (c : Row → 𝓞 F) (n : ℕ) : 0 ≤ offSum c n := sum_nonneg fun _ _ => norm_nonneg _

theorem sum_norm_contact (c : Row → 𝓞 F) (hn : 0 < n) :
    ∑ ξ ∈ mesh F n, ‖contact c ξ‖ = 1 + offSum c n := by
  classical
  rw [← add_sum_erase _ _ (zero_mem_mesh hn),contact_zero,norm_one,offSum]

theorem off_le (hn : 0 < n) (hc : ∀ i, IsCoprime (c i) (n:𝓞 F)) :
    offSum c n ≤ ((1-density F n)/density F n)^2 := by
  classical
  apply le_trans _ (ram_off_cube hn)
  refine le_of_eq (sum_congr rfl fun ξ hξ => ?_)
  have h := (mem_mesh hn).mp (mem_of_mem_erase hξ)
  rw [contact_killed _ hn h,prod_congr rfl (fun i _ => ram_pull hn h (hc i)),
    prod_const,card_univ,norm_pow]
  rfl

theorem summable_off (hc : Admissible c) : Summable (fun p : PrimeNat => offSum c p.val) := by
  obtain ⟨C,hC,h⟩ := density_ratio (F:=F)
  have ht : Tendsto (fun p : PrimeNat => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  refine (((Real.summable_nat_pow_inv (p:=2)).mpr (by decide)).mul_left (C^2) |>.subtype
    Nat.Prime).of_norm_bounded_eventually ?_
  filter_upwards [eventually_all.mpr (fun i => ht.eventually (eventually_gt_atTop (Nm (c i))))]
    with p hp
  rw [Real.norm_of_nonneg (off_nonneg ..)]
  have hcop i : IsCoprime (c i) (p.val:𝓞 F) := (cop_prime p.property _).mpr fun hd =>
    (hp i).not_ge (Nat.le_of_dvd (Nm_pos (hc.ne i)) hd)
  apply (off_le p.property.pos hcop).trans
  dsimp only [Function.comp_apply]
  rw [← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (density_le _))
    (density_pos p.property.pos).le) (h _ p.property) _

theorem summable_log_density (hc : Admissible c) :
    Summable (fun p : PrimeNat => Real.log (localDensity c p.val)) := by
  classical
  have h : Summable (fun p : PrimeNat => localDensity c p.val - 1) := by
    refine (summable_off hc).of_norm_bounded fun p => ?_
    rw [← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,
      ← contact_sum _ p.property.pos,
      ← add_sum_erase _ _ (zero_mem_mesh p.property.pos),contact_zero,add_sub_cancel_left]
    exact norm_sum_le ..
  simpa using Real.summable_log_one_add_of_summable h

private theorem sum_via_support {ι J : Type*} {f : ι → ℂ} {s : J → Finset ι}
    {L : Filter J} [L.NeBot] {B : ℝ} {x : ℂ}
    (hs : ∀ i, f i ≠ 0 → ∀ᶠ j in L, i ∈ s j)
    (hb : ∀ j, ∑ i ∈ s j, ‖f i‖ ≤ B)
    (hx : Tendsto (fun j => ∑ i ∈ s j, f i) L (𝓝 x)) :
    HasSum f x := by
  classical
  have he (t : Finset ι) : ∀ᶠ j in L, ∀ i ∈ s j ∪ t, i ∉ s j → f i = 0 := by
    filter_upwards [((t.filter (fun i => f i ≠ 0)).eventually_all).mpr
      (fun i hi => hs i (mem_filter.mp hi).2)] with j hj i hi hn
    exact not_ne_iff.mp fun h => hn (hj _ (mem_filter.mpr ⟨(mem_union.mp hi).resolve_left hn,h⟩))
  have h : Summable f := by
    refine (summable_of_sum_le (c:=B) (fun i => norm_nonneg (f i)) ?_).of_norm
    intro t
    obtain ⟨j,hj⟩ := (he t).exists
    apply le_trans _ (hb j)
    rw [sum_subset (s₂ := s j ∪ t) subset_union_left
      (fun i hi hn => by rw [hj i hi hn,norm_zero])]
    exact sum_le_sum_of_subset_of_nonneg subset_union_right fun _ _ _ => norm_nonneg _
  suffices x = ∑' i, f i by rw [this]; exact h.hasSum
  refine tendsto_nhds_unique hx (tendsto_def.mpr fun U hU => ?_)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (h.hasSum.eventually (p:= (· ∈ U)) hU)
  filter_upwards [he t] with j hj
  change ∑ i ∈ s j, f i ∈ U
  rw [sum_subset subset_union_left hj]
  exact ht _ subset_union_right

theorem singular_series (hc : Admissible c) :
    ∃ d : ℝ, 0 < d ∧ HasSum (contact c) (d : ℂ) := by
  let d := Real.exp (∑' p : PrimeNat, Real.log (localDensity c p.val))
  have h : Tendsto (fun s : Finset PrimeNat => ∏ p ∈ s, localDensity c p.val)
      atTop (𝓝 d) :=
    Real.hasProd_of_hasSum_log (fun p => localDensity_pos hc p.property.pos)
      (summable_log_density hc).hasSum
  refine ⟨d,Real.exp_pos _,sum_via_support
    (B := Real.exp (∑' p : PrimeNat, offSum c p.val)) (fun _ => contact_support hc) ?_ ?_⟩
  · intro s
    have e : ∑ ξ ∈ mesh F (wheel s), ‖contact c ξ‖ =
        ∏ p ∈ s, ∑ ξ ∈ mesh F p.val, ‖contact c ξ‖ :=
      contact_wheel normHom.toMonoidHom c s
    rw [e, prod_congr rfl (fun p _ => sum_norm_contact c p.property.pos)]
    exact (Real.prod_one_add_le_exp_sum _ (fun _ => off_nonneg ..)).trans
      (Real.exp_le_exp.mpr ((summable_off hc).sum_le_tsum _ fun _ _ => off_nonneg ..))
  · refine h.ofReal.congr fun s => ?_
    rw [Complex.ofReal_prod]
    symm
    exact (contact_wheel (MonoidHom.id _) c s).trans
      (prod_congr rfl (fun p _ => contact_sum c p.property.pos))

end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
