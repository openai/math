module
public import OAI.NumberTheory.ShaFiniteness.Section.Basic
public import OAI.NumberTheory.ShaFiniteness.Adelic.Conjugate
public import OAI.NumberTheory.RankCircuits.EC.Weierstrass
import OAI.NumberTheory.RankCircuits.EC.CoeffField
import OAI.NumberTheory.ShaFiniteness.Green.Clear

/-!
# Weierstrass spanning set

Normalized monomials in any of the section spaces are Galois-equivariant
and uniformly bounded (exponential in degree).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


variable (E : Geo) (m d : ℕ)

def monS (i : Weight (m^2*d)) := lowerS E m d (E.T.mon (m^2*d) i.val)

lemma Sects_monS (i) : monS E m d i ∈ Sects E m d :=
  Sects_lowerS (E.T.sec_mon i.property)

lemma covariant_monS (K) (i) :
    Covariant (fun g => E.auto g) K (monS E m d i) := by
  intro g _ P
  let x : E.Match g := ⟨(P.up, (E.auto g P).up), by
    change E.auto g (pr _) = pr _
    simp⟩
  change E.T.mon (m^2*d) i.val (E.second x) / E.T.lead (m • E.second x) ^ d =
    g (E.T.mon (m^2*d) i.val (E.first x) / E.T.lead (m • E.first x) ^ d)
  rw [map_div₀,E.mon_ratio,map_pow, ← map_nsmul, ← map_nsmul,E.lead_ratio,E.ratio_nsmul]
  rw [pow_mul]
  mon_eq

lemma feeS_monS (w i P) :
    feeS E m d w (monS E m d i) P ≤ E.slack w ^ (2*(m^2*d)) := by
  obtain ⟨x,rfl⟩ := pr_surjective P
  rw [feeS_pr, monS, raiseS_lowerS (E.T.sec_mon i.property),
    div_le_iff₀ (E.weight_pos ..)]
  exact E.mon_bound w i.property x

variable {E m d}

lemma Sects.expansion {f} (hf : f ∈ Sects E m d) :
    ∃ c : Weight (m^2*d) → ℂ, f = ∑ i, c i • monS E m d i := by
  obtain ⟨c,h⟩ := (mem_Sects.mp hf).expansion
  refine ⟨c, raiseS_injective E m d ?_⟩
  funext x
  rw [h,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, monS, raiseS_lowerS (E.T.sec_mon i.property)]
  rfl

lemma Sects.conj {f} (hf : f ∈ Sects E m d) (g) :
    conjFn (fun a => E.auto a) g f ∈ Sects E m d := by
  obtain ⟨c,rfl⟩ := Sects.expansion hf
  rw [conjFn_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [conjFn_smul, (covariant_monS E m d ⊥ i).conj (fixes_bot g)]
  exact Submodule.smul_mem _ _ (Sects_monS ..)

variable (E m d)

lemma span_monS :
    Submodule.span ℂ (Set.range (monS E m d)) = Sects E m d := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Sects_monS ..
  · intro f hf
    obtain ⟨c,rfl⟩ := Sects.expansion hf
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma cheap_span_Sects :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ,
      Submodule.span ℂ {f | f ∈ Sects E 1 d ∧
        Covariant (fun g => E.auto g) ⊥ f ∧
        (∀ (p : Nat.Primes) (e : Pad p) P, feeS E 1 d (.fin e) f P ≤ 1) ∧
        (∀ g P, feeS E 1 d (.inf g) f P ≤ Real.exp (C * d))} =
      Sects E 1 d := by
  obtain ⟨a,ha,hclr⟩ := clear_slack E
  let B := (a:ℝ) * max 2 (E.Cgeo:ℝ)
  have hB : 1 ≤ B := by mist only [show 1 ≤ (a:ℝ) by exact_mod_cast ha]
  refine ⟨2 * Real.log B,by mist only [hB],fun d => ?_⟩
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h => h.1
  conv => lhs; rw [← span_monS]
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have hb (w P) : feeS E 1 d w ((a:ℂ)^(2*d) • monS E 1 d i) P ≤
      (w.v a * E.slack w) ^ (2*d) := by
    rw [feeS_smul,map_pow,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (w.v.nonneg _) _)
    simpa using feeS_monS E 1 d w i P
  have ne : (a:ℂ)^(2*d) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne')
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ ne]
  refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Sects_monS ..), ?_, ?_, ?_⟩
  · intro g hg x
    rw [Pi.smul_apply,Pi.smul_apply,covariant_monS E 1 d ⊥ i g hg]
    simp
  · intro p e P
    exact (hb _ _).trans (pow_le_one₀ (by mist only) (hclr p e))
  · intro g P
    refine (hb _ _).trans (le_of_eq ?_)
    rw [World.inf_nat,E.slack_inf]
    change B ^ _ = _
    rw [show 2 * Real.log B * d = ((2*d : ℕ) : ℝ) * Real.log B by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by mist only [hB])]

end OAI.NumberTheory.ShaFiniteness
