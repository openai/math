module
public import OAI.NumberTheory.ShaFiniteness.Jets.TransferTrack
public import OAI.NumberTheory.ShaFiniteness.Jets.RamTrack
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial Classical Jet

variable {K : Amb} {I : Type*} {k : ℕ} {p : Nat.Primes}
    {e : ℂ ≃+* Cp p} {Y : I → ℂ[X]} {x : I → Jet k ℂ}

namespace Record

lemma shift (h : Record K e Y x) (r : ℕ) :
    Record K e Y (fun i => (Jet.trunc k (Y i)) ^ r * x i) := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨X^r * f, mul_mem (pow_mem polys.x _) hf, fun i => ?_⟩
  simp [h]

lemma shorten [Finite I] (h : Record K e Y x) (hy : ∀ i, Y i ∈ polys (slice K e)) :
    ∃ f ∈ polys (slice K e), (∀ i, x i = Jet.trunc k (f.comp (Y i))) ∧
      f.degree < (Nat.card I * k : ℕ) := by
  obtain ⟨g,hg,h⟩ := h
  let := Fintype.ofFinite I
  let M := ∏ i, (X-C ((Y i).eval 0)) ^ k
  have hm : M ∈ polys (slice K e) := prod_mem fun i _ =>
    pow_mem (sub_mem polys.x (polys.c (polys.eval (hy i) (zero_mem _)))) _
  have monic : M.Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
  refine ⟨g %ₘ M, polys.mod hg hm monic, fun i => ?_, ?_⟩
  · rw [h, Jet.trunc_eq, ← sub_comp]
    rw [show g - g %ₘ M = M * (g /ₘ M) from (sub_eq_iff_eq_add'.mpr (modByMonic_add_div g M).symm)]
    obtain ⟨q,hq⟩ : (X-C ((Y i).eval 0)) ^ k ∣ M :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [mul_comp, hq, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow_of_dvd
    rw [X_dvd_iff]
    simp [coeff_zero_eq_eval_zero]
  · refine (degree_modByMonic_lt _ monic).trans_eq ?_
    rw [degree_eq_natDegree monic.ne_zero,natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)]
    simp [Nat.card_eq_fintype_card, natDegree_pow]

lemma blocks [Finite I] (h : Record K e Y x) (hy : ∀ i, Y i ∈ polys (slice K e))
    {n : ℕ} (hn : Nat.card I ≤ n) :
    ∃ c : Fin n → Fin k → K, (∀ r j, (c r j : ℂ) ∈ slice K e) ∧
      ∀ i (l : Fin k), cf l (x i) =
        ∑ r, ∑ j, (c r j : ℂ) * cf l (Jet.trunc k (Y i) ^ (j.val + r.val * k)) := by
  obtain ⟨f,hf,h,hd⟩ := h.shorten hy
  let a (i) : K := ⟨f.coeff i,(polys.cf hf i).1⟩
  refine ⟨fun r j => a (j.val + r.val * k),fun _ _ => polys.cf hf _,fun i l => ?_⟩
  have hd' : f.natDegree < n*k := by
    have : Nonempty I := ⟨i⟩
    rcases eq_or_ne f 0 with rfl|hne
    · rw [natDegree_zero]
      exact Nat.mul_pos (Nat.card_pos.trans_le hn) (Fin.pos l)
    rw [degree_eq_natDegree hne] at hd
    exact (WithBot.coe_lt_coe.mp hd).trans_le (Nat.mul_le_mul_right _ hn)
  rw [h, Jet.trunc, aeval_comp]
  rw [f.as_sum_range_C_mul_X_pow' hd', ← Fin.sum_univ_eq_sum_range, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  simp [a,Nat.mul_comm,Jet.algebraMap_eq]

end Record

lemma row_cf (x : K) (r : ℕ) (j l : Fin k) :
    (Gauge.rows x k r j l : ℂ) =
      cf l (Jet.trunc k (rowVar x) ^ (j.val + r*k)) := by
  rw [← map_pow, cf_trunc, rowVar, mul_pow, ← C_pow, coeff_C_mul,
    coeff_one_add_X_pow]
  simp [Gauge.rows]

lemma cf_prod (p q : Jet k ℂ) (l : Fin k) :
    cf l (p*q) = ∑ j, cf j p * toe q j l := by
  have : NeZero k := ⟨(Fin.pos l).ne'⟩
  have h (p : Jet k ℂ) (j) : toe p 0 j = cf j p := by
    rw [toe_coeff, ite_eq_left (Fin.zero_le _), Fin.val_zero, show diff j 0 = j by ext; simp]
  rw [← h, map_mul, Matrix.mul_apply]
  simp only [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma rowSpan [Finite I] {h : I → K} {M : I → Matrix (ι × Fin k) (ι × Fin k) K}
    {B : I → Matrix ι ι (Jet k ℂ)}
    (copy : ∀ i, Copy (M i) (flat (B i)))
    (hy : ∀ i, rowVar (h i) ∈ polys (slice K e))
    (recB : ∀ x y, Record K e (fun i => rowVar (h i)) (fun i => B i x y))
    {n : ℕ} (hn : Nat.card I ≤ n) (r : ℕ) :
    ∃ D : Fin n → Matrix (ι × Fin k) (ι × Fin k) K,
      (∀ s x y, (D s x y : ℂ) ∈ slice K e) ∧
      ∀ i, separate (fun _ => Gauge.rows (h i) k r) * M i =
        ∑ s, D s * separate (fun _ => Gauge.rows (h i) k s.val) := by
  choose c mem eq using fun (x y : ι) (j : Fin k) =>
    ((recB x y).shift (j.val+r*k)).blocks hy hn
  refine ⟨fun s => Matrix.of fun x y => c x.1 y.1 x.2 s y.2, fun _ _ _ => mem .., fun i => ?_⟩
  refine Matrix.ext fun x y => Subtype.ext ?_
  simp only [separate_mul, Matrix.sum_apply, mul_separate, Matrix.of_apply]
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
    copy i _ _, flat_apply, row_cf]
  simpa only [cf_prod] using eq x.1 y.1 x.2 i y.2

variable {E : Geo} {u : Param} [NumberField K] [IsGalois ℚ K] {A : Arena E u K}
    {v : FinEmb K p} {τ : Gal(K/ℚ)} {d : ℕ} [NeZero d]

theorem Fixture.ram_path (F : Fixture A d) {z : Gal(K/ℚ) → Pt}
    (need : A.Need p) (hz : ∀ σ, F.Site (z σ))
    (hf : Still v τ z ∨ A.Follows v τ z) :
    ∃ a : Circle v τ → Option (Arc E K),
      (Still v τ z → ∀ σ, a σ = none) ∧
      (∀ σ, F.LocalPath (v.comp σ.val) (z σ.val) (a σ)) ∧
      ∀ j, Dyad j → ∀ k r,
        ∃ D : Fin (Module.finrank ℚ K + 1) → LeafMat K d j k,
          (∀ s (σ : Circle v τ), LocalMat (v.comp σ.val) (D s)) ∧
          ∀ σ : Circle v τ,
            separate (fun _ => Gauge.rows (A.h σ.val) k r) *
              Ring.inverse (F.forward (z σ.val) (a σ) j k) =
              ∑ s, D s * separate (fun _ => Gauge.rows (A.h σ.val) k s.val) := by
  obtain ⟨e,he,a,hs,t⟩ := ram_track need (fun σ => (hz σ).point) hf
  have ball (σ : Circle v τ) : SameBall e (v.comp σ.val) :=
    fun x hx => (inertia_eval σ.property x (by rw [← he]; exact hx.2)).2
  have card : Nat.card (Circle v τ) ≤ Module.finrank ℚ K := by
    simpa only [IsGalois.card_aut_eq_finrank] using Nat.card_le_card_of_injective
      (fun σ : Circle v τ => σ.val) Subtype.val_injective
  refine ⟨a,hs,fun σ => Site.localPath need (hz τ) t (ball σ) σ (hz _),
    fun j hj k r => ?_⟩
  obtain ⟨D,hm,h⟩ := rowSpan (h := fun σ : Circle v τ => A.h σ.val)
    (fun σ => (hz σ.val).forward_inv (a σ) hj k)
    (node_poly A e) (Site.record_inv need (hz τ) hj t k) (Nat.le_succ_of_le card) r
  exact ⟨D,fun s σ x y => ball σ _ (hm s x y),h⟩

end OAI.NumberTheory.ShaFiniteness.Jets
