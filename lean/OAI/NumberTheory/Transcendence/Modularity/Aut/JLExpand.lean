module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GSplit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable


@[expose] public section
noncomputable section

open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.Modularity.JL

variable {p : Primes}

open GLq

def pstep (p : Primes) (m : ℕ) (j : Fin (p^m)) : GLq p :=
  n p j.val * a p (πq p ^ m)

theorem U_pow {R : Type*} [Semiring R] (π : Rep R (GLq p)) (m : ℕ) :
    U π ^ m = ∑ j, π.ρ (pstep p m j) := by
  induction m with
  | zero =>
    simp [pstep]
    change (1 : Module.End R π) = (Fintype.card (Fin (p.val ^ 0)) : Module.End R π)
    rw [Fintype.card_fin, pow_zero, Nat.cast_one]
  | succ m ih =>
    rw [pow_succ', ih]
    conv_lhs => rw [U, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv
      (finProdFinEquiv.trans (finCongr (pow_succ p.val m).symm))
    rintro ⟨j, i⟩
    rw [← map_mul]
    congr 1
    unfold pstep
    rw [← mul_assoc, mul_assoc (n _ _), G2.a_n, ← mul_assoc,
      ← AddChar.map_add_eq_mul, mul_assoc, ← map_mul, ← pow_succ']
    simp

private lemma step_quot (m k : ℕ) (i : Fin (p^m)) (j : Fin (p^k)) :
    (pstep p m i)⁻¹ * pstep p k j =
      n p (((πq p ^ m)⁻¹ : ℚ_[p]ˣ).val * (j.val-i.val)) * a p ((πq p ^ m)⁻¹ * πq p ^ k) := by
  rw [pstep, pstep, mul_inv_rev, ← map_inv, ← AddChar.map_neg_eq_inv, ← mul_assoc,
    mul_assoc (a _ _), ← AddChar.map_add_eq_mul, G2.a_n, mul_assoc, ← map_mul,
    neg_add_eq_sub]

private lemma depth_le {m k : ℕ} {i : Fin (p^m)} {j : Fin (p^k)}
    (h : (pstep p m i)⁻¹ * pstep p k j ∈ Subgroup.normalizer (K p : Set (GLq p))) :
    m ≤ k := by
  rw [step_quot] at h
  generalize (_ * ((j.val:ℚ_[p]) - i.val)) = x at h
  replace h := (Subgroup.mem_normalizer_iff.mp h (n p 1)).mp (by simp)
  rw [mul_assoc (n _ _), G2.a_n, mul_one, ← mul_assoc, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel_right,
    ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    add_comm x, add_neg_cancel_right, n_mem_K, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_πq, norm_mul,
    norm_inv, norm_pow, norm_pow] at h
  rwa [norm_q, inv_mul_le_one₀ (pow_pos (r_pos _) _),
    pow_le_pow_iff_right_of_lt_one₀ (r_pos _) (r_lt _)] at h

private lemma n_int {x : ℚ_[p]} (h : n p x ∈ Subgroup.normalizer (K p : Set (GLq p))) :
    ‖x‖ ≤ 1 := by
  replace h := (Subgroup.mem_normalizer_iff.mp h _).mp (w_mem_K p)
  rw [← AddChar.map_neg_eq_inv, mem_K] at h
  simpa using h.1 0 0

lemma pstep_sep {m k : ℕ} {i : Fin (p^m)} {j : Fin (p^k)}
    (h : (pstep p m i)⁻¹ * pstep p k j ∈ Subgroup.normalizer (K p : Set (GLq p))) :
    m=k ∧ i.val=j.val := by
  have hm := depth_le h
  have hi := (Subgroup.normalizer (K p : Set (GLq p))).inv_mem h
  rw [mul_inv_rev, inv_inv] at hi
  cases le_antisymm hm (depth_le hi)
  refine ⟨rfl, (Nat.ModEq.eq_of_lt_of_lt ?_ j.isLt i.isLt).symm⟩
  rw [step_quot, inv_mul_cancel, map_one, mul_one] at h
  replace h := n_int h
  rw [norm_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, val_πq, norm_inv,
    norm_pow, norm_q,
    inv_mul_le_one₀ (pow_pos (r_pos _) _)] at h
  replace h := (small p m (j.val:ℤ_[p]) i.val).mp (by simpa using h)
  rwa [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff] at h

open Module.End

private lemma eigen₂ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (f g : Module.End ℂ V) (h : Commute f g) :
    ∃ (v : V) (a b : ℂ), v ≠ 0 ∧ f v = a • v ∧ g v = b • v := by
  obtain ⟨a, ha⟩ := exists_eigenvalue f
  have : Nontrivial (eigenspace f a) := Submodule.nontrivial_iff_ne_bot.mpr ha
  let k : Module.End ℂ (eigenspace f a) :=
    g.restrict (fun _ hx => mapsTo_genEigenspace_of_comm h a 1 hx)
  obtain ⟨b, hb⟩ := exists_eigenvalue k
  obtain ⟨v, hv⟩ := hb.exists_hasEigenvector
  exact ⟨v, a, b, fun h => hv.2 (Subtype.ext h), mem_eigenspace_iff.mp v.2,
    congrArg Subtype.val (mem_eigenspace_iff.mp hv.1)⟩

private lemma large_root (t d : ℂ) :
    ∃ a : ℂ, a * (t-a)=d ∧ ‖d‖ ≤ ‖a‖^2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4 * d) (Nat.ofNat_pos (n := 2))
  let a := (t+s)/2
  have e : a * (t-a)=d := by unfold a; linear_combination -hs/4
  rw [←e, norm_mul]
  rcases le_total ‖a‖ ‖t-a‖ with h | h
  · exact ⟨t-a, by ring, by rw [sq]; gcongr⟩
  · exact ⟨a, rfl, by rw [sq]; gcongr⟩

private lemma U_d (π : Rep.{0} ℂ (GLq p)) (v : π) (hv : v ∈ π.Fixed (K p)) :
    U π (π.ρ (d p (πq p)) v) = (p:ℂ) • S π v := by
  rw [U_apply, S_apply]
  trans ∑ _ : Fin p, π.ρ (z p (πq p)) v
  swap; · simp [Nat.cast_smul_eq_nsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_apply, ← map_mul, mul_assoc, G2.a_d, ← G2.z_comm, map_mul, mul_apply,
    π.mem_Fixed.mp hv _ ((n_mem_K ..).mpr (by simpa using (i.val:ℤ_[p]).property))]

private lemma comm_T (π : Rep.{0} ℂ (GLq p)) (f : Module.End ℂ π)
    (h : ∀ x, Commute f (π.ρ x)) : Commute f (T π) := by
  unfold T U
  exact Commute.add_right (Commute.sum_right _ _ _ fun _ _ => h _) (h _)

private lemma expand_aux (π : Rep.{0} ℂ (GLq p))
    (hun : ∀ g v (c : ℂ), v ≠ 0 → π.ρ g v = c • v → ‖c‖ = 1)
    (L : Submodule ℂ π) [FiniteDimensional ℂ L] [Nontrivial L]
    (hK : L ≤ π.Fixed (K p)) (hT : ∀ ⦃x⦄, x ∈ L → T π x ∈ L)
    (hS : ∀ ⦃x⦄, x ∈ L → S π x ∈ L) :
    ∃ (v : π) (α : ℂ), v ≠ 0 ∧ (p:ℝ) ≤ ‖α‖^2 ∧ U π v = α • v := by
  -- Stabilize a spherical eigenvector at the larger root;
  -- nonvanishing by unitarity.
  have hc := comm_T π (S π) fun x => (show Commute _ _ from G2.z_comm _ x).map π.ρ
  obtain ⟨x, s, t, hx, hs, ht⟩ := eigen₂ ((S π).restrict hS) ((T π).restrict hT)
    (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hc.eq x))
  replace hx : (x:π) ≠ 0 := fun e => hx (Subtype.ext e)
  replace hs : S π x = s • (x:π) := congrArg Subtype.val hs
  replace ht : U π x = t • (x:π) - π.ρ (d p (πq p)) x :=
    eq_sub_iff_add_eq.mpr (congrArg Subtype.val ht)
  obtain ⟨a, e, ha⟩ := large_root t (p * s)
  rw [norm_mul, hun _ _ _ hx hs, mul_one, Complex.norm_natCast] at ha
  refine ⟨a • (x:π) - π.ρ (d p (πq p)) x, a, ?_, ha, ?_⟩
  · intro h
    rw [hun _ _ _ hx (sub_eq_zero.mp h).symm, one_pow] at ha
    exact ha.not_gt (Nat.one_lt_cast.mpr p.prop.one_lt)
  · rw [map_sub, map_smul, U_d _ _ (hK x.2), ht, hs, smul_smul, ← e, ← smul_smul, ← smul_sub,
      sub_smul]
    congr 1
    abel

open Filter Topology

variable {Bads : Finset Primes}

private def atPlace (Bads : Finset Primes) (p : Primes) : GLq p →* GLAd.Away Bads :=
  (R.prAway K Bads).comp (GLAd.single p)

private lemma at_same (hp : p ∉ Bads) (x : GLq p) : (atPlace Bads p x).val p = x :=
  (R.prAway_apply_notMem K (S := Bads) hp _).trans (R.single_same ..)

private lemma at_diff {q : Primes} (hne : q ≠ p) (x : GLq p) : (atPlace Bads p x).val q = 1 := by
  simp [atPlace, R.mask_apply, GLAd.single, hne]

variable (τ : Rep.{0} ℂ (GLAd.Away Bads))

private lemma get_level (hτ : τ.IsSmooth) (v : τ) :
    ∃ H, H.IsCO ∧ v ∈ τ.Fixed H ∧ ∀ x ∈ H, ∀ q, x.val q ∈ K q := by
  have e : ∀ᶠ x : GLAd.Away Bads in 𝓝 1, x.val ∈ GLAd.K :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds GLAd.co_K.nhds
  obtain ⟨H, hH, h⟩ := Subgroup.exists_co ((hτ v).and e)
  exact ⟨H, hH, τ.mem_Fixed.mpr (fun _ hx => (h hx).1),
    fun _ hx => (GLAd.mem_K _).mp (h hx).2⟩

variable [Hecke]

private lemma expand_at (had : τ.IsAdm) [Nontrivial τ]
    (hun : ∀ g v (c : ℂ), v ≠ 0 → τ.ρ g v = c • v → ‖c‖ = 1) :
    ∃ p ∉ Bads, ∃ (v : τ) (α : ℂ), v ≠ 0 ∧ (p:ℝ) ≤ ‖α‖^2 ∧
      U (τ.pull (atPlace Bads p)) v = α • v := by
  -- Find a compact-open level H with spherical factor at p.
  obtain ⟨v, hv⟩ := exists_ne (0 : τ)
  obtain ⟨H, hH, hf, hk⟩ := get_level τ had.smooth v
  have ep : ∀ᶠ p in cofinite, ∀ x ∈ K p, atPlace Bads p x ∈ H :=
    R.eventually_single K (s := (R.prAway K Bads) ⁻¹' (H : Set (GLAd.Away Bads)))
      ((R.continuous_prAway K Bads).continuousAt.preimage_mem_nhds (by rw [map_one]; exact hH.nhds))
  have ep' : ∀ᶠ p in cofinite, p ∉ Bads := by simp
  obtain ⟨p, hp, hH'⟩ := (ep'.and ep).exists
  refine ⟨p, hp, ?_⟩

  -- H-invariant space is stable under T and S.
  let j := atPlace Bads p
  let π := τ.pull j
  have hL : τ.Fixed H ≤ π.Fixed (K p) :=
    fun _ hx => π.mem_Fixed.mpr fun _ hy => τ.mem_Fixed.mp hx _ (hH' _ hy)
  have := had.finite H hH.isOpen
  have : Nontrivial (τ.Fixed H) := ⟨⟨⟨v, hf⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have comm (g) (a) (e : Commute (g.val p) a) : Commute (τ.ρ g) (π.ρ a) := by
    suffices Commute g (j a) from this.map τ.ρ
    refine Subtype.ext (RestrictedProduct.ext _ _ fun q => ?_)
    change g.val q * (atPlace Bads p a).val q = (atPlace Bads p a).val q * g.val q
    rcases eq_or_ne q p with rfl | hne
    · rw [at_same hp]; exact e
    · rw [at_diff hne, mul_one, one_mul]
  apply expand_aux π (fun g => hun (j g)) (τ.Fixed H) hL
  · intro x hx
    apply τ.mem_Fixed.mpr
    intro g hg
    let b := g * (j (g.val p))⁻¹
    have eb : b.val p = 1 := by
      change g.val p * ((atPlace Bads p (g.val p)).val p)⁻¹ = 1
      rw [at_same hp, mul_inv_cancel]
    have hb := comm_T π (τ.ρ b) fun a => comm b a (by rw [eb]; exact Commute.one_left _)
    have hK := hk _ hg p
    have hm : b ∈ H := H.mul_mem hg (H.inv_mem (hH' _ hK))
    have he := π.mem_Fixed.mp (Hecke.T_mem (hL hx)) _ hK
    change τ.ρ (j _) _ = _ at he
    rw [show g = b * j (g.val p) from (inv_mul_cancel_right ..).symm, map_mul, mul_apply, he,
      ← mul_apply, hb.eq, mul_apply, τ.mem_Fixed.mp hx _ hm]
  · intro x hx
    apply τ.mem_Fixed.mpr
    intro g hg
    rw [S_apply, ← mul_apply, (comm g _ (G2.z_comm _ _).symm).eq, mul_apply, τ.mem_Fixed.mp hx _ hg]

/-- Amplifying translations in the away factor. -/
structure Amplifier where
  L : Subgroup (GLAd.Away Bads)
  co : L.IsCO
  v : τ
  ne : v ≠ 0
  mem : v ∈ τ.Fixed L
  count : ℕ → ℕ
  pos (n) : 0 < count n
  step : ∀ n, Fin (count n) → GLAd.Away Bads
  sep {m n i j x} (hx : x ∈ L)
    (hz : step n j * x * (step m i)⁻¹ ∈ Subgroup.center (GLAd.Away Bads)) :
    m=n ∧ i.val=j.val
  amplify (n) : ∃ a : ℂ, (count n : ℝ) ≤ ‖a‖^2 ∧ ∑ i, τ.ρ (step n i) v = a • v

theorem amplifier (had : τ.IsAdm) [Nontrivial τ]
    (hun : ∀ g v (c : ℂ), v ≠ 0 → τ.ρ g v = c • v → ‖c‖ = 1) :
    Nonempty (Amplifier τ) := by
  obtain ⟨p, hp, v, a, hv, ha, he⟩ := expand_at τ had hun
  obtain ⟨L, hL, hf, hk⟩ := get_level τ had.smooth v
  let j := atPlace Bads p
  let f (n : ℕ) (i : Fin (p^n)) := j (pstep p n i)
  refine ⟨⟨L, hL, v, hv, hf, fun n => p^n, fun _ => pow_pos p.prop.pos _, f, ?_, ?_⟩⟩
  swap
  · intro n
    refine ⟨a^n, ?_, ?_⟩
    · rw [Nat.cast_pow, norm_pow, pow_right_comm]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha n
    · have e : HasEigenvector (U (τ.pull j)) a v := ⟨mem_eigenspace_iff.mpr he, hv⟩
      replace e := e.pow_apply n
      rw [U_pow, LinearMap.sum_apply] at e
      exact e
  · intro m n i k x hx hz
    let y := f n k * x * (f m i)⁻¹
    have hz' : y.val p ∈ Subgroup.center (GLq p) := by
      refine Subgroup.mem_center_iff.mpr fun g => ?_
      rw [← at_same hp g]
      exact congrArg (fun t : GLAd.Away Bads => t.val p)
        (Subgroup.mem_center_iff.mp hz (j g))
    have heq : (f m i)⁻¹ * f n k = y * x⁻¹ := by
      apply mul_right_cancel (b := x)
      rw [inv_mul_cancel_right]
      apply mul_left_cancel (a := f m i)
      rw [Subgroup.mem_center_iff.mp hz (f m i)]
      simp [← mul_assoc]
    apply pstep_sep
    rw [← at_same hp (pstep _ _ i), ← at_same hp (pstep _ _ k)]
    change ((f m i)⁻¹ * f n k).val p ∈ _
    rw [heq]
    exact (Subgroup.normalizer _).mul_mem (Subgroup.center_le_normalizer _ hz')
      (Subgroup.le_normalizer ((K p).inv_mem (hk x hx p)))

end OAI.NumberTheory.Transcendence.Modularity.JL
