module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Tate
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Plus
import OAI.NumberTheory.Transcendence.Arith.Local.CycloBasis

/-!
# Banach norms on rational PD thickenings

* On `BT` we use the unit ball `PD`; norm values in the values of Qp.
  Functoriality by contractions; transitions to shorter lengths strict;
  closed filtration.
* Specialization to complete algebraically closed fields K like Cp:
  projection θ to K. Leading symbol bound: a term θ(y) t^r in the jet,
  with no lower terms and arbitrary higher terms, forces norm at least
  |θ(y)| |ζ_p-1|^r |r!| (by integrality of symbol in PD). Uniform
  `BT.denominator` for Qp coefficients using discreteness.
* `BPos.lattice` of elements integral through some jet length.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

namespace BT

open Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S]
variable [FontaineBase p R]
variable {L L' : ℕ∞}

private lemma primitive_factor {a : PD p R L ⊤} (ha : a ≠ 0) :
    ∃ (i : ℕ) (b : PD p R L ⊤), a = (p : PD p R L ⊤)^i * b ∧
      ¬(p : PD p R L ⊤) ∣ b := by
  classical
  have h : ∃ i : ℕ, ¬(p : PD p R L ⊤)^i ∣ a :=
    not_forall.mp (fun hd => ha ((PD.whole _ _ _ _).sep hd))
  have hs := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he, pow_zero] at hs
    exact (hs (one_dvd _)).elim
  | succ i =>
    obtain ⟨b,hb⟩ := not_not.mp (Nat.find_min h (show i < Nat.find h by omega))
    exact ⟨i,b,hb,fun h' => hs (by rw [he, pow_succ, hb]; exact mul_dvd_mul_left _ h')⟩

lemma inc_act (c : ℤ_[p]) (a : PD p R L ⊤) :
    inc (algebraMap ℤ_[p] (PD p R L ⊤) c * a) = (c : ℚ_[p]) • inc a := by
  rw [map_mul, AlgHom.commutes, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BT p R L)]
  rfl

private lemma primitive_le {a b : PD p R L ⊤} {c d : ℚ_[p]}
    (ha : ¬(p : PD p R L ⊤) ∣ a) (he : c • inc a = d • inc b) :
    ‖c‖ ≤ ‖d‖ := by
  by_contra! h
  have cp := (norm_nonneg _).trans_lt h
  have hu : ‖d/c‖ < 1 := by rw [norm_div]; exact (div_lt_one cp).mpr h
  let u : ℤ_[p] := ⟨d/c,hu.le⟩
  have hb : algebraMap ℤ_[p] (PD p R L ⊤) u * b = a := by
    apply inj
    rw [inc_act, show (u : ℚ_[p]) = c⁻¹*d by rw [← div_eq_inv_mul],
      mul_smul, ← he, inv_smul_smul₀ (norm_pos_iff.mp cp)]
  apply ha
  rw [← hb]
  apply dvd_mul_of_dvd_left
  rw [← map_natCast (algebraMap ℤ_[p] (PD p R L ⊤))]
  exact map_dvd _ ((PadicInt.norm_lt_one_iff_dvd u).mp hu)

private lemma norm_ex (x : BT p R L) :
    ∃ r : ℝ, (∃ (c : ℚ_[p]) (a : PD p R L ⊤), x = c • inc a ∧ r = ‖c‖) ∧
      ∀ (d : ℚ_[p]) (b : PD p R L ⊤), x = d • inc b → r ≤ ‖d‖ := by
  obtain ⟨n,b,h⟩ := clear x
  by_cases hb : b = 0
  · have hx : x = 0 := (unit.pow n).mul_right_inj.mp (by rw [h, hb, map_zero, mul_zero])
    exact ⟨0, ⟨0, 0, by rw [hx,zero_smul], by rw [norm_zero]⟩, fun _ _ _ => norm_nonneg _⟩
  obtain ⟨i,a,rfl,ha⟩ := primitive_factor hb
  let c := ((p : ℚ_[p])^n)⁻¹ * (p : ℚ_[p])^i
  have hx : x = c • inc a := by
    unfold c
    rw [mul_smul, eq_inv_smul_iff₀ (pow_ne_zero _ (by
      exact_mod_cast (Fact.out : p.Prime).ne_zero))]
    simpa [Algebra.smul_def] using h
  exact ⟨‖c‖, ⟨c,a,hx,rfl⟩, fun _ _ he => primitive_le ha (hx.symm.trans he)⟩

@[no_expose] instance : Norm (BT p R L) := ⟨fun x => (norm_ex x).choose⟩

lemma norm_exists (x : BT p R L) :
    ∃ (c : ℚ_[p]) (a : PD p R L ⊤), x = c • inc a ∧ ‖x‖ = ‖c‖ :=
  (norm_ex x).choose_spec.1

lemma norm_bound {x : BT p R L} {c : ℚ_[p]} {a : PD p R L ⊤}
    (h : x = c • inc a) : ‖x‖ ≤ ‖c‖ :=
  (norm_ex x).choose_spec.2 _ _ h

lemma norm_ball (x : BT p R L) (c : ℚ_[p]) :
    ‖x‖ ≤ ‖c‖ ↔ ∃ a, x = c • inc a := by
  refine ⟨fun h => ?_, fun ⟨_,he⟩ => norm_bound he⟩
  obtain ⟨d,a,rfl,he⟩ := norm_exists x
  rw [he] at h
  by_cases hc : c = 0
  · simp only [hc,norm_zero, norm_le_zero_iff] at h
    exact ⟨a,by rw [hc,h]⟩
  let u : ℤ_[p] := ⟨d/c,by rw [norm_div, div_le_one (norm_pos_iff.mpr hc)]; exact h⟩
  exact ⟨algebraMap ℤ_[p] _ u * a, by
    rw [inc_act, smul_smul, show (u : ℚ_[p]) = d/c from rfl, mul_div_cancel₀ _ hc]⟩

private lemma nonneg (x : BT p R L) : 0 ≤ ‖x‖ := by
  obtain ⟨c, _, _, hc⟩ := norm_exists x
  rw [hc]; exact norm_nonneg _

private lemma zero (x : BT p R L) : ‖x‖ = 0 ↔ x = 0 := by
  rw [le_antisymm_iff, and_iff_left (nonneg x), ← norm_zero (E:=ℚ_[p]),
    norm_ball]
  simp

private lemma ultra_right {x y : BT p R L} (h : ‖x‖ ≤ ‖y‖) :
    ‖x+y‖ ≤ ‖y‖ := by
  obtain ⟨c,a,rfl,hc⟩ := norm_exists y
  rw [hc] at h ⊢
  obtain ⟨b,rfl⟩ := (norm_ball x c).mp h
  exact norm_bound (a:=b+a) (by rw [map_add, smul_add])

private lemma ultra (x y : BT p R L) : ‖x+y‖ ≤ max ‖x‖ ‖y‖ := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact (ultra_right h).trans (le_max_right _ _)
  · rw [add_comm]; exact (ultra_right h).trans (le_max_left _ _)

private lemma smul_le (c : ℚ_[p]) (x : BT p R L) :
    ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
  obtain ⟨d,a,rfl,hd⟩ := norm_exists x
  rw [hd, ← norm_mul, smul_smul]
  exact norm_bound rfl

private lemma core : NormedSpace.Core ℚ_[p] (BT p R L) where
  norm_nonneg := nonneg
  norm_triangle x y := (ultra x y).trans
    (max_le (le_add_of_nonneg_right (nonneg _)) (le_add_of_nonneg_left (nonneg _)))
  norm_eq_zero_iff := zero
  norm_smul c x := by
    apply le_antisymm (smul_le _ _)
    by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul]; exact nonneg _
    have h := smul_le c⁻¹ (c • x)
    rwa [inv_smul_smul₀ hc, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr hc)] at h

@[no_expose] instance : MetricSpace (BT p R L) :=
  (NormedAddCommGroup.ofCore core).toMetricSpace

instance : NormedCommRing (BT p R L) where
  dist_eq x y := by exact (NormedAddCommGroup.ofCore core).dist_eq x y
  norm_mul_le x y := by
    obtain ⟨c,a,rfl,hc⟩ := norm_exists x
    obtain ⟨d,b,rfl,hd⟩ := norm_exists y
    rw [hc, hd, ← norm_mul, smul_mul_smul_comm, ← map_mul]
    exact norm_bound rfl

instance : NormedAlgebra ℚ_[p] (BT p R L) where
  norm_smul_le := by exact smul_le

instance : IsUltrametricDist (BT p R L) where
  dist_triangle_max x y z := by
    simpa only [dist_eq_norm, sub_add_sub_cancel] using ultra (x-y) (y-z)

lemma unit_ball (x : BT p R L) :
    ‖x‖ ≤ 1 ↔ ∃ a, inc a = x := by
  simpa [eq_comm] using norm_ball x 1

lemma norm_inc_le (a : PD p R L ⊤) : ‖inc a‖ ≤ 1 :=
  (unit_ball _).mpr ⟨_,rfl⟩

lemma norm_one_le : ‖(1 : BT p R L)‖ ≤ 1 := by
  rw [← map_one inc]
  exact norm_inc_le _

instance [Nontrivial (BT p R L)] : NormOneClass (BT p R L) where
  norm_one := by
    refine le_antisymm norm_one_le
      (le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr (one_ne_zero : (1 : BT p R L) ≠ 0)))
    simpa using norm_mul_le (1 : BT p R L) 1

lemma norm_of_le (L : ℕ∞) (x : Ainf p R) : ‖of L x‖ ≤ 1 := by
  rw [← inc_of]; exact norm_inc_le _

lemma norm_t_le (e : Cyclo p R) (L : ℕ∞) : ‖t e L‖ ≤ 1 := by
  rw [← inc_t]; exact norm_inc_le _

lemma norm_dvd (n : ℕ) (a : PD p R L ⊤) :
    ‖inc a‖ ≤ ‖(p : ℚ_[p])‖ ^ n ↔ (p : PD p R L ⊤)^n ∣ a := by
  rw [← norm_pow, norm_ball]
  simp_rw [Algebra.smul_def, map_pow, map_natCast]
  rw [← map_natCast inc, ← map_pow]
  simp_rw [← map_mul, inj.eq_iff]
  rfl

instance : CompleteSpace (BT p R L) := by
  let B : ℕ → ℝ := fun n => ‖(p : ℚ_[p])‖ ^ n
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine Metric.complete_of_convergent_controlled_sequences B
    (fun n => pow_pos (norm_pos_iff.mpr hp) _) (fun u hu => ?_)
  have h0 (n : ℕ) : ‖u n - u 0‖ ≤ 1 := by
    simpa [B, dist_eq_norm] using (hu 0 n 0 n.zero_le le_rfl).le
  choose a ha using fun n => (unit_ball _).mp (h0 n)
  obtain ⟨x,hx⟩ := (PD.whole p R L ⊤).complete a (fun n => by
    rw [← norm_dvd, map_sub, ha, ha, sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact (hu n (n+1) n n.le_succ le_rfl).le)
  have hB : Tendsto B atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one
  refine ⟨inc x + u 0, tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
      (fun _ => dist_nonneg) (fun n => ?_))⟩
  change dist (u n) _ ≤ _
  rw [dist_comm, dist_eq_norm, ← sub_sub_eq_add_sub, ← ha, ← map_sub]
  exact (norm_dvd _ _).mpr (hx n)

lemma contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    (f : BT p R L →ₗ[ℚ_[p]] E) (h : ∀ a, ‖f (inc a)‖ ≤ 1) (x) :
    ‖f x‖ ≤ ‖x‖ := by
  obtain ⟨c,a,rfl,hc⟩ := norm_exists x
  rw [hc, map_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h a)

variable [FontaineBase p S]

lemma norm_extend (f : PD p R L ⊤ →+* PD p S L' ⊤) (x) :
    ‖extend f x‖ ≤ ‖x‖ :=
  contraction (extend f).toLinearMap (fun a => by
    change ‖extend f _‖ ≤ 1
    rw [extend_inc]; exact norm_inc_le _) x

lemma continuous_extend (f : PD p R L ⊤ →+* PD p S L' ⊤) :
    Continuous (extend f) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x => by rw [one_mul]; exact norm_extend f x)

lemma extend_eq {g : BT p R L →ₐ[ℚ_[p]] BT p S L'}
    {f : PD p R L ⊤ →+* PD p S L' ⊤}
    (h : ∀ x, g (inc x) = inc (f x)) :
    g = extend f :=
  AlgHom.ext (extAlg (fun x => by rw [h, extend_inc]))
lemma norm_lower (hl : L' ≤ L) (x : BT p R L) :
    ‖lower hl x‖ ≤ ‖x‖ :=
  by rw [extend_eq (lower_inc hl)]; exact norm_extend _ x

lemma continuous_lower (hl : L' ≤ L) : Continuous (lower (p:=p) (R:=R) hl) :=
  by rw [extend_eq (lower_inc hl)]; exact continuous_extend _

lemma norm_map (f : R →+* S) (x : BT p R L) : ‖map p L f x‖ ≤ ‖x‖ :=
  by rw [extend_eq (map_inc p L f)]; exact norm_extend _ x

lemma continuous_map (f : R →+* S) : Continuous (map p L f) := by
  rw [extend_eq (map_inc p L f)]; exact continuous_extend _

lemma norm_φ (x : BT p R ⊤) : ‖φ x‖ ≤ ‖x‖ := by
  rw [extend_eq φ_inc]; exact norm_extend _ x

lemma continuous_φ : Continuous (φ (p:=p) (R:=R)) := by
  rw [extend_eq φ_inc]; exact continuous_extend _

lemma closed_fil (i) : IsClosed (fil p R L i : Set (BT p R L)) := by
  rcases le_total (i : ℕ∞) L with h|h
  · exact (Set.ext (mem_fil h) : (fil p R L i : Set (BT p R L)) = {x | lower h x = 0}).symm ▸
      isClosed_eq (continuous_lower h) continuous_const
  · rw [show (fil p R L i : Set (BT p R L)) = {0} from Set.ext (mem_fil_end h)]
    exact isClosed_singleton

lemma norm_exists_fil {i x} (hx : x ∈ fil p R L i) :
    ∃ (c : ℚ_[p]) (a : PD p R L ⊤), a ∈ PD.fil p R L ⊤ i ∧ x = c • inc a ∧ ‖x‖ = ‖c‖ := by
  obtain ⟨c,a,rfl,hc⟩ := norm_exists x
  by_cases h : c = 0
  · exact ⟨c,0,zero_mem _,by rw [h, zero_smul, zero_smul],hc⟩
  rw [Algebra.smul_def, Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff_ne_zero.mpr h).map _),
    inc_fil] at hx
  exact ⟨c,a,hx,rfl,hc⟩

lemma lower_strict_fil (hl : L' ≤ L) {i y} (hy : y ∈ fil p R L' i) :
    ∃ x ∈ fil p R L i, lower hl x = y ∧ ‖x‖ = ‖y‖ := by
  obtain ⟨c,a,ha,rfl,hc⟩ := norm_exists_fil hy
  obtain ⟨b,hb,rfl⟩ := PD.lower_surj_fil hl le_rfl ha
  have he : lower hl (c • inc b) = c • inc (PD.lower hl le_rfl b) := by
    rw [map_smul, lower_inc]
  refine ⟨_, ?_, he, le_antisymm ?_ ?_⟩
  · rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ ((inc_fil _ _).mpr hb)
  · rw [hc]; exact norm_bound rfl
  · rw [← he]; exact norm_lower _ _

lemma lower_strict (hl : L' ≤ L) (y : BT p R L') :
    ∃ x, lower hl x = y ∧ ‖x‖ = ‖y‖ := by
  obtain ⟨x,-,hx⟩ := lower_strict_fil hl (mem_zero y)
  exact ⟨x,hx⟩

/-! ### Symbol bounds -/

variable {i : ℕ}

lemma graded_ker (e : Cyclo p R) (hi : (i : ℕ∞) < L) (x) :
    x * inc (PD.γ L ⊤ e i) ∈ fil p R L (i+1) ↔ x ∈ fil p R L 1 := by
  obtain ⟨n,a,h⟩ := clear x
  rw [fil_clear (unit.pow n) h, ← Ideal.unit_mul_mem_iff_mem _ (unit.pow n),
    ← mul_assoc, h, ← map_mul, inc_fil, PD.graded_ker e hi]

lemma symbol_lift (e : Cyclo p R) {x} (hx : x ∈ fil p R L i) :
    ∃ y, x - y * inc (PD.γ L ⊤ e i) ∈ fil p R L (i+1) ∧ ‖y‖ ≤ ‖x‖ := by
  obtain ⟨c,a,ha,rfl,hc⟩ := norm_exists_fil hx
  obtain ⟨b,hb⟩ := PD.graded_surj e ha
  refine ⟨c • inc b, ?_, hc.symm ▸ ?_⟩
  · rw [smul_mul_assoc, ← smul_sub, ← map_mul, ← map_sub, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ ((inc_fil _ _).mpr hb)
  · exact norm_bound rfl

lemma symbol_bound (e : Cyclo p R) (hi : (i : ℕ∞) < L) {x y}
    (hx : x - y * inc (PD.γ L ⊤ e i) ∈ fil p R L (i+1)) :
    ∃ z, y - z ∈ fil p R L 1 ∧ ‖z‖ ≤ ‖x‖ := by
  have hf : x ∈ fil p R L i := by
    have hγ := (inc_fil _ _).mpr (PD.γ_mem L ⊤ e i)
    simpa using add_mem (fil_anti i.le_succ hx) (Ideal.mul_mem_left _ y hγ)
  obtain ⟨z,hz,hn⟩ := symbol_lift e hf
  refine ⟨z, (graded_ker e hi _).mp ?_, hn⟩
  rw [sub_mul]
  simpa only [sub_sub_sub_cancel_left] using sub_mem hz hx

lemma symbol_t (e : Cyclo p R) {x y}
    (hx : x - y * t e L ^ i ∈ fil p R L (i+1)) :
    x - (y * of L ((Ainf.ε e 1 - 1)^i * (i.factorial : Ainf p R))) *
        inc (PD.γ L ⊤ e i) ∈ fil p R L (i+1) := by
  have h := (inc_fil _ _).mpr (PD.t_pow_first (L:=L) e i)
  rw [map_sub, map_pow, inc_t, map_mul, inc_of] at h
  simpa only [mul_sub, sub_add_sub_cancel, mul_assoc] using
    add_mem hx (Ideal.mul_mem_left _ y h)

end BT

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

namespace Cyclo

/-! Root properties in a p-adic field. -/

lemma primitive_of_ne {R : Type*} [CommRing R] (e : Cyclo p R)
    (hp : (p : R) ≠ 0) (n) : IsPrimitiveRoot (e.z n) (p^n) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  cases n with
  | zero => rw [e.start, orderOf_one, pow_zero]
  | succ n =>
    refine orderOf_eq_prime_pow ?_ (e.pow_root _)
    induction n with
    | zero =>
      rw [pow_zero, pow_one]
      exact fun h => hp (by simpa [h] using e.primitive)
    | succ n ih =>
      rw [pow_succ', pow_mul, e.compat]
      exact ih

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

lemma primitive_coe (e : Cyclo p (integers K)) (n) :
    IsPrimitiveRoot (e.z n : K) (p^n) :=
  (e.map (algebraMap _ K)).primitive_of_ne (by
    rw [← map_natCast (algebraMap ℚ_[p] K), Ne, map_eq_zero]
    exact_mod_cast (Fact.out : p.Prime).ne_zero) n

lemma norm_shift (e : Cyclo p (integers K)) (n) :
    ‖(e.z (n+1) : K) - 1‖ ^ (p^n*(p-1)) = ‖(p : ℚ_[p])‖ := by
  rw [← Nat.totient_prime_pow_succ (Fact.out : p.Prime),
    (e.primitive_coe (n+1)).ultra_norm_sub_one_pow,
    ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']

lemma norm_first (e : Cyclo p (integers K)) :
    ‖(e.z 1 : K) - 1‖ ^ (p-1) = ‖(p : ℚ_[p])‖ := by
  simpa using e.norm_shift 0

end Cyclo

namespace BT

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] [IsAlgClosed K]
local notation "O" => integers K
variable {L : ℕ∞}

section
variable (hl : 0 < L)

def θ : BT p O L →ₐ[ℚ_[p]] K :=
  (PA.fieldIso p K).toAlgHom.comp (theta hl)

lemma θ_def (x : BT p O L) : θ hl x = PA.fieldIso p K (theta hl x) := by rfl

lemma θ_surj : Function.Surjective (θ (p:=p) (K:=K) hl) :=
  (PA.fieldIso p K).surjective.comp (theta_surj hl)

lemma θ_zero (x : BT p O L) : θ hl x = 0 ↔ x ∈ fil p O L 1 := by
  rw [θ_def, map_eq_zero_iff _ (PA.fieldIso p K).injective, theta_zero]

lemma θ_inc (a : PD p O L ⊤) :
    θ hl (inc a) = (PadicFinish.un (PA.whole_int p K) (PD.θ hl a) : K) := by
  rw [θ_def, theta_inc, ← PA.fieldIso_of_of p K, PadicFinish.of_un]

lemma θ_ε (e : Cyclo p O) (n) : θ hl (of L (Ainf.ε e n)) = (e.z n : K) := by
  rw [θ_def, theta_of, Ainf.θ_ε, PA.fieldIso_of_of]

lemma norm_θ (x : BT p O L) : ‖θ hl x‖ ≤ ‖x‖ :=
  contraction (θ hl).toLinearMap (fun a => by
    change ‖θ hl _‖ ≤ 1
    rw [θ_inc]
    exact (PadicFinish.un (PA.whole_int p K) (PD.θ hl a)).property) x

lemma continuous_θ : Continuous (θ (p:=p) (K:=K) hl) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x => by rw [one_mul]; exact norm_θ _ _)

lemma θ_ball (a : K) :
    ‖a‖ ≤ 1 ↔ ∃ x : BT p O L, θ hl x = a ∧ ‖x‖ ≤ 1 := by
  constructor
  · intro ha
    obtain ⟨y,hy⟩ := PD.θ_surj hl (PadicFinish.of p O ⟨a,ha⟩)
    exact ⟨inc y,by rw [θ_inc, hy, PadicFinish.un_of], norm_inc_le y⟩
  · rintro ⟨x,rfl,hx⟩
    exact (norm_θ hl x).trans hx

lemma θ_lower {L'} (h : L ≤ L') (x : BT p O L') :
    θ hl (lower h x) = θ (hl.trans_le h) x := by
  rw [θ_def, theta_lower, θ_def]

include hl in
lemma θ_nontrivial : Nontrivial (BT p O L) :=
  (θ_surj hl).nontrivial

end

lemma θ_proj {n : ℕ} (hn : 0 < (n : ℕ∞)) (x : BDPlus p) :
    θ hn (BPos.proj n x) = BDPlus.θ p x := by
  rw [θ_def, theta_proj, BDPlus.θ_def]

lemma θ_pos (x : BT p (integers ℂ_[p]) ⊤) :
    BDPlus.θ p (pos x) = θ (by simp) x := by
  rw [BDPlus.θ_def, theta_pos, θ_def]

variable {r : ℕ}

lemma leading_bound (e : Cyclo p O) (hl : 0 < L) (hr : (r : ℕ∞) < L) {x y}
    (hx : x - y * t e L ^ r ∈ fil p O L (r+1)) :
    ‖θ hl y‖ * (‖(e.z 1 : K) - 1‖ ^ r * ‖(r.factorial : ℚ_[p])‖) ≤ ‖x‖ := by
  obtain ⟨z,hz,hn⟩ := symbol_bound e hr (symbol_t e hx)
  rw [← θ_zero hl, map_sub, sub_eq_zero, map_mul, map_mul (of L), map_pow, map_sub,
    map_one, map_natCast, map_mul, map_pow, map_sub, map_one, θ_ε, map_natCast] at hz
  rw [← norm_algebraMap' K (r.factorial : ℚ_[p]), map_natCast, ← norm_pow, ← norm_mul,
    ← norm_mul, hz]
  exact (norm_θ hl z).trans hn

private lemma discrete {x y : ℚ_[p]} (h : ‖x‖ < ‖y‖) :
    ‖x‖ ≤ ‖y‖ * ‖(p : ℚ_[p])‖ := by
  have hpos := (norm_nonneg _).trans_lt h
  have h1 : ‖x/y‖ < (p : ℝ) ^ (0 : ℤ) := by
    rw [norm_div, zpow_zero]; exact (div_lt_one hpos).mpr h
  rw [Padic.norm_p, mul_comm, ← div_le_iff₀ hpos]
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).mp h1

private lemma nat_le {a b : ℕ} (h : a ∣ b) :
    ‖(b : ℚ_[p])‖ ≤ ‖(a : ℚ_[p])‖ := by
  obtain ⟨c,rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

private lemma shift_bound (r : ℕ) {d : ℝ} (h : 0 ≤ d) (hd : d^(p-1) = ‖(p : ℚ_[p])‖) :
    ‖((r+1).factorial : ℚ_[p])‖ ^ r * ‖(p : ℚ_[p])‖ < d ^ r := by
  have hp := (Fact.out : p.Prime).one_lt
  have h1 : d < 1 :=
    lt_of_pow_lt_pow_left₀ (p-1) zero_le_one (by rw [hd, one_pow]; exact Padic.norm_p_lt_one)
  have h0 : 0 < d :=
    lt_of_pow_lt_pow_left₀ (p-1) h (by
      rw [hd, zero_pow (by omega), norm_pos_iff]
      exact_mod_cast (Fact.out : p.Prime).ne_zero)
  by_cases hr : r < p-1
  · refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))) ?_
    rw [← hd]
    exact pow_lt_pow_right_of_lt_one₀ h0 h1 hr
  · have he : ‖((r+1).factorial : ℚ_[p])‖ ≤ d :=
      le_trans (nat_le (Nat.dvd_factorial (Fact.out : p.Prime).pos (by omega))) (by
        rw [← hd]; exact (pow_le_pow_of_le_one h h1.le (show 1 ≤ p-1 by omega)).trans_eq (pow_one d))
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he r) (norm_nonneg _))
      (mul_lt_of_lt_one_right (pow_pos h0 _) Padic.norm_p_lt_one)

private lemma denominator_numeric {d : ℝ} (h : 0 ≤ d) (hd : d^(p-1) = ‖(p : ℚ_[p])‖)
    {a c : ℚ_[p]} (hc : ‖c‖ * (d^r * ‖(r.factorial : ℚ_[p])‖) ≤ ‖a‖) :
    ‖((r+1).factorial : ℚ_[p])^(r+1) * c‖ ≤ ‖a‖ := by
  by_contra! ha
  have hp := norm_pos_iff.mp ((norm_nonneg _).trans_lt ha)
  have hf : 0 < ‖(r.factorial : ℚ_[p])‖ :=
    norm_pos_iff.mpr (by exact_mod_cast r.factorial_ne_zero)
  apply (hc.trans (discrete ha)).not_gt
  rw [norm_mul, norm_pow, mul_comm _ ‖c‖, mul_assoc]
  apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr (right_ne_zero_of_mul hp))
  rw [pow_succ, mul_right_comm]
  exact mul_lt_mul_of_nonneg_of_pos
    (shift_bound r h hd) (nat_le (Nat.factorial_dvd_factorial r.le_succ))
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) hf

/-- Uniform integral estimate on the leading Tate-symbol coefficient.
The displayed denominator works at every prime and depends only on the degree. -/
lemma denominator (e : Cyclo p O) (hl : 0 < L) (hr : (r : ℕ∞) < L) {x y}
    (hx : x - y * t e L ^ r ∈ fil p O L (r+1)) (c : ℚ_[p])
    (he : θ hl y = algebraMap ℚ_[p] K c) :
    ‖((r+1).factorial : ℚ_[p])^(r+1) * c‖ ≤ ‖x‖ := by
  obtain ⟨a,_,_,ha⟩ := norm_exists x
  rw [ha]
  apply denominator_numeric (norm_nonneg _) e.norm_first
  have h := leading_bound e hl hr hx
  rwa [he, norm_algebraMap', ha] at h

lemma denom_norm (e : Cyclo p O) (hr : (r : ℕ∞) < L) (c : ℚ_[p]) :
    ‖((r+1).factorial : ℚ_[p])^(r+1) * c‖ ≤ ‖c • (t e L ^ r)‖ :=
  denominator e (bot_le.trans_lt hr) hr (by rw [Algebra.smul_def, sub_self]; exact zero_mem _)
    c (AlgHom.commutes _ _)

lemma denom_t {n : ℕ} (hr : r < n) (e : Cyclo p O) (c : ℚ_[p])
    (hx : ‖c • (t e n ^ r)‖ ≤ 1) :
    ‖((r+1).factorial : ℚ_[p])^(r+1) * c‖ ≤ 1 :=
  (denom_norm e (by exact_mod_cast hr) c).trans hx

end BT

namespace BPos

variable {R S : Type*} [CommRing R] [CommRing S] [FontaineBase p R] [FontaineBase p S]
variable {m n : ℕ}

variable (p R) in
/-- The subring integral through a given jet length. -/
def lattice (n : ℕ) : Subring (BPos p R) :=
  BT.inc.toRingHom.range.comap (proj n).toRingHom

lemma lattice_mem (x : BPos p R) : x ∈ lattice p R n ↔ ‖proj n x‖ ≤ 1 := by
  rw [BT.unit_ball]; rfl

lemma lattice_anti (h : m ≤ n) : lattice p R n ≤ lattice p R m := by
  intro x hx
  rw [lattice_mem, ← lower_proj (m:=m) (n:=n) (by exact_mod_cast h)]
  exact (BT.norm_lower _ _).trans ((lattice_mem _).mp hx)

lemma fil_lattice {x} (hx : x ∈ fil p R n) : x ∈ lattice p R n := by
  rw [lattice_mem, (proj_zero _ _).mpr hx, norm_zero]
  exact zero_le_one

lemma lattice_of (n) (a : Ainf p R) : of a ∈ lattice p R n := by
  rw [lattice_mem, proj_of]
  exact BT.norm_of_le _ _

lemma lattice_t (n) (e : Cyclo p R) : t e ∈ lattice p R n := by
  rw [lattice_mem, proj_t]
  exact BT.norm_t_le _ _

lemma lattice_zp (n) (c : ℤ_[p]) :
    algebraMap ℤ_[p] _ c ∈ lattice p R n := by
  rw [← of_zp]
  exact lattice_of _ _

lemma lattice_ac (n) (a : AC p R) :
    BT.pos (BT.inc a) ∈ lattice p R n := by
  rw [lattice_mem, BT.proj_pos, BT.proj, BT.lower_inc]
  exact BT.norm_inc_le _

lemma lattice_map (f : R →+* S) {x} (hx : x ∈ lattice p R n) :
    map p f x ∈ lattice p S n := by
  rw [lattice_mem, ← map_proj]
  exact (BT.norm_map _ _).trans ((lattice_mem _).mp hx)

lemma lattice_rep (x : BPos p R) :
    x ∈ lattice p R n ↔ ∃ a, x - BT.pos (BT.inc a) ∈ fil p R n := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (BT.unit_ball _).mp ((lattice_mem _).mp h)
    obtain ⟨a,rfl⟩ := PD.lower_surj le_top le_rfl y
    exact ⟨a,by rw [← proj_eq, BT.proj_pos, BT.proj, BT.lower_inc, hy]⟩
  · rintro ⟨a,ha⟩
    simpa using add_mem (fil_lattice ha) (lattice_ac n a)

/-- Integral jet evaluation. -/
def jet (n : ℕ) : lattice p R n →+* PD p R n ⊤ :=
  (RingEquiv.ofLeftInverse
    (f:=BT.inc.toRingHom)
    (g:=Function.invFun BT.inc)
    (Function.leftInverse_invFun BT.inj)).symm.toRingHom.comp
    (((proj n).toRingHom.comp (lattice p R n).subtype).codRestrict
      BT.inc.toRingHom.range (fun x => x.property))

lemma inc_jet (x : lattice p R n) :
    BT.inc (jet n x) = proj n x :=
  Function.invFun_eq x.property

lemma jet_fil {i} {x : lattice p R n} (hx : (x : BPos p R) ∈ fil p R i) :
    jet n x ∈ PD.fil p R n ⊤ i := by
  rw [← BT.inc_fil, inc_jet]
  exact proj_fil n hx

lemma jet_map (f : R →+* S) {x : lattice p R n} {y : lattice p S n}
    (hy : map p f x = y) :
    PD.map p n ⊤ f (jet n x) = jet n y := by
  apply BT.inj
  rw [← BT.map_inc, inc_jet, inc_jet, map_proj, hy]

lemma jet_of (n) (a : Ainf p R) :
    jet n ⟨of a,lattice_of n a⟩ = PD.of n ⊤ a := by
  apply BT.inj
  rw [inc_jet, BT.inc_of]
  exact proj_of _ _

lemma jet_t (n) (e : Cyclo p R) :
    jet n ⟨t e,lattice_t n e⟩ = PD.t n ⊤ e := by
  apply BT.inj
  rw [inc_jet, BT.inc_t]
  exact proj_t _ _

end BPos

namespace BDPlus

/-- Integral jets. -/
abbrev lattice (p : ℕ) [Fact p.Prime] (n : ℕ) : Subring (BDPlus p) :=
  BPos.lattice p (integers ℂ_[p]) n

variable {n : ℕ}

lemma lattice_act (g : GQp p) {x} (hx : x ∈ lattice p n) :
    act g x ∈ lattice p n := by
  rw [act_def]; exact BPos.lattice_map _ hx

lemma lattice_θ (hn : 0 < n) {x} (hx : x ∈ lattice p n) :
    ‖θ p x‖ ≤ 1 := by
  rw [← BT.θ_proj (n:=n) (by exact_mod_cast hn)]
  exact (BT.norm_θ _ _).trans ((BPos.lattice_mem _).mp hx)

lemma lattice_denom {r : ℕ} (h : r < n) (e : Cyclo p (integers ℂ_[p])) (c : ℚ_[p])
    (hx : c • BPos.t e ^ r ∈ lattice p n) :
    ‖((r+1).factorial : ℚ_[p])^(r+1) * c‖ ≤ 1 := by
  have hm := (BPos.lattice_mem _).mp hx
  rw [map_smul, map_pow, BPos.proj_t] at hm
  exact BT.denom_t h e c hm

end BDPlus
end
end OAI.NumberTheory.Transcendence.Deep
