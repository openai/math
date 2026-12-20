module

public import OAI.NumberTheory.ShaFiniteness.Seed.Cheap
import OAI.NumberTheory.RankCircuits.EC.Sampling
import OAI.NumberTheory.ShaFiniteness.Section.Perturb
import OAI.NumberTheory.ShaFiniteness.Green.Scale
import OAI.NumberTheory.ShaFiniteness.Section.Balance
import OAI.NumberTheory.ShaFiniteness.Adelic.Entropy

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

variable {ι : Type*} {E : Geo} {p : Nat.Primes}
  {d k : ℕ} {f : Pt → ℂ}

/-- Approximate zeros at k well-spaced samples imply smallness on the disk. -/
lemma disk_bound (hp : E.Good p) {e : Pad p}
    (hf : f ∈ Sects E 1 d)
    (h : ∀ P, feeS E 1 d (.fin e) f P ≤ 1)
    {P : Pt} (x : Fin k → Pt)
    (hx : ∀ i, dst E e P (x i) ≤ rad p)
    (hs : Pairwise (fun i j => dst E e (x i) (x j) = rad p))
    (hb : ∀ i, feeS E 1 d (.fin e) f (x i) ≤ rad p ^ k) :
    feeS E 1 d (.fin e) f P ≤ rad p ^ k := by
  by_contra! hn
  have hne : f ≠ 0 := by
    intro h0
    rw [(feeS_eq_zero ..).mpr (show f P = 0 by simp [h0])] at hn
    exact (pow_pos (rad_pos p) _).not_gt hn
  obtain ⟨R,hR,c,hc,he⟩ := Sects.factor_one hf hne (.fin e)
  simp_rw [E.delta_good e hp] at he
  change ∀ Q, _ = c * ∏ i, dst E e Q (R i) at he
  have hc' : c ≤ 1 := by
    obtain ⟨Q,hQ⟩ := E.avoid_points (.fin e) R
    simp only [E.delta_good e hp, E.slack_good e hp, one_pow, World.loss_fin, mul_one] at hQ
    have hQ' (i) : dst E e Q (R i) = 1 := (dst_one ..).antisymm (hQ i)
    simpa [he Q, hQ'] using h Q
  have hex (i) : ∃ j, dst E e (R j) (x i) < rad p := by
    obtain ⟨S,hS,hnear⟩ := Sects.root_near hf ((hx i).trans_lt (rad_lt p))
      ((hb i).trans_lt hn)
    obtain ⟨j,rfl⟩ := (hR _).mp hS
    exact ⟨j,hnear.trans_le (hx i)⟩
  choose j hj using hex
  have ji : Function.Injective j := by
    intro a b eq
    by_contra ne
    have ht := dst_triangle E e (x a) (R (j a)) (x b)
    exact (hs ne).not_lt (ht.trans_lt (max_lt (dst_lt_flip (hj _)) (by rw [eq]; exact hj b)))
  let s := Finset.univ.image j
  have sc : s.card = k := by simp [s,Finset.card_image_of_injective _ ji]
  apply hn.not_ge
  rw [he]
  calc
    _ ≤ ∏ i, dst E e P (R i) :=
      mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => dst_nonneg ..) hc'
    _ ≤ ∏ i ∈ s, dst E e P (R i) :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
        (fun _ _ => dst_nonneg ..) (fun _ _ _ => dst_one ..)
    _ ≤ ∏ _i ∈ s, rad p := Finset.prod_le_prod₀ (fun _ _ => dst_nonneg ..) (by
      intro i hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      exact dst_le (hx a) (dst_flip (hj a).le))
    _ = _ := by rw [Finset.prod_const,sc]

variable {K : Amb} [NumberField K] {C H : ℝ}

/-- A section simultaneously small at finitely many local points per place. -/
private lemma sparse_samples [Fintype ι] (hp : E.Good p)
    (x : ι → Pad p → Pt) (hx : ∀ i e, x i e ∈ Defined E (K ⊔ padQ e))
    (hc : CheapSpan E C) (hd : 0 < d)
    (m : ℕ) (hm : k * Fintype.card ι < m * d)
    (hH : log d + (m * log p.val + (adelicCost K + 1) + log (finrank ℚ K) + log 2)
      + C*d ≤ H) :
    ∃ f, Cheap E K d H f ∧ f ≠ 0 ∧
      ∀ i e, IsRep K e → feeS E 1 d (.fin e) f (x i e) ≤ rad p ^ k := by
  have hr : finrank ℂ (Sects E 1 d) = d := by rw [finrank_Sects]; all_goals simp [hd]
  have hb := subspace_basis_subset _ (hc.span K d)
  rw [hr] at hb
  obtain ⟨b,hb⟩ := hb
  change ∀ i, Cheap E K d (C*d) (b i) at hb
  let F (a : Fin d → K) := b.equivFun.symm (fun i => (a i : ℂ))
  have hcov (a) : OnField E K (F a) :=
    (covariant_iff b (fun i => (hb i).cov) _).mpr (fun i => (a i).property)
  have hfin (a : Fin d → K) {q} (e : Pad q) (ha : ∀ i, ‖e (a i)‖ ≤ 1) (P) :
      feeS E 1 d (.fin e) (F a) P ≤ 1 := by
    rw [show (1 : ℝ) = 1 * 1 by norm_num]
    exact basis_bound_fin e b _ _ (pow_nonneg (green_pos ..).le _) zero_le_one zero_le_one
      (fun i => (hb i).fin e P) ha
  choose z hz hv using fun i e => green_realize hp e (hx i e)
  let Φ (a) (i) (e : Pad p) := (F a).val (x i e) * z i e ^ d
  have he (a i e) : ‖e (Φ a i e)‖ = feeS E 1 d (.fin e) (F a) (x i e) := by
    change (World.fin e).v (_ * _) = _
    rw [map_mul,map_pow,hv,feeS,one_smul]
  obtain ⟨a,han,ha,h⟩ := local_samples K k m Φ
    (fun a b i e => by
      have hf : F (a-b) = F a - F b := map_sub _ _ _
      dsimp only [Φ]
      rw [hf]
      exact sub_mul ..)
    (fun a i e _ => (K ⊔ padQ e).mul_mem
      (((hcov a).mono le_sup_left).mem_of_defined (hx i e))
      ((K ⊔ padQ e).pow_mem (hz i e) d))
    (fun a i e _ hi => by rw [he]; exact hfin a e hi _)
    (by simpa using hm)
  simp_rw [he] at h
  refine ⟨(F a).val, ⟨(F a).property,hcov a,?_,?_⟩, ?_, h⟩
  · intro q e P
    apply hfin
    intro i
    have ht := ha i (.fin ⟨_,padRes K e⟩)
    rw [Divisor.arch_fin,exp_zero] at ht
    exact ht
  · intro σ P
    apply le_trans _ (exp_le_exp.mpr hH)
    rw [add_assoc (log d), exp_add, exp_log (Nat.cast_pos.mpr hd), exp_add]
    simpa only [Fintype.card_fin] using! basis_bound_arch σ b (fun i => (a i : ℂ)) P
        (pow_nonneg (green_pos ..).le _) (exp_pos _).le
        (fun i => (hb i).arch σ P) (fun i => ha i (place K (.inf σ)))
  · intro hf
    have hz : (fun i => (a i : ℂ)) = (0 : Fin d → ℂ) :=
      b.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext hf)
    exact han (funext fun i => Subtype.ext (congrFun hz i))

lemma sparse [Fintype ι] (hp : E.Good p)
    {A : Pad p → ι → Pt} (hA : Marks E K A) (hk : k ≤ p.val)
    (hc : CheapSpan E C) (hd : 0 < d)
    (m : ℕ) (hm : k * (Fintype.card ι * k) < m * d)
    (hH : log d + (m * log p.val + (adelicCost K + 1) + log (finrank ℚ K) + log 2)
      + C*d ≤ H) :
    ∃ f, Tight E K A k d H f ∧ f ≠ 0 := by
  choose x hxd hx hs using fun i e => samples e le_sup_right (hA.defined e i) hk
  obtain ⟨f,hf,hne,h⟩ := sparse_samples (k := k) hp (fun ij : ι × Fin k => fun e => x ij.1 e ij.2)
    (fun ij e => hxd ij.1 e ij.2) hc hd m (by simpa using hm) hH
  refine ⟨f, ⟨hf, ?_⟩, hne⟩
  intro e i P hP
  obtain ⟨e',he',g,hg,hi⟩ := toRep K e
  rw [← fee_iso hf.cov hg hi]
  rw [← hA.dst_auto hg hi] at hP
  exact disk_bound hp hf.mem (hf.fin _) (x i e')
    (fun j => dst_le hP (dst_flip (hx i e' j))) (hs i e') (fun j => h (i,j) e' he')

end Seed
end OAI.NumberTheory.ShaFiniteness
