module
public import OAI.NumberTheory.ShaFiniteness.Seed.Auxiliary.Template
public import OAI.NumberTheory.ShaFiniteness.Section.Perturb
public import OAI.NumberTheory.ShaFiniteness.Pad.Iso

/-!
# Perturbing the template divisor

All roots of a sufficiently close global section are defined
(in twisted sense) over a specified local torsion extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


namespace Seed.Aux

variable {E : Geo} {m : ℕ} {q : Nat.Primes}

def LocalSplit (T : Twist E) (m : ℕ) (e : Pad q) (f : Pt → ℂ) : Prop :=
  (∀ P, feeS E m 1 (.fin e) f P ≤ 1) ∧
  (∃ (ι : Type) (_ : Fintype ι) (R : ι → Pt), SplitS E m 1 f R) ∧
  ∃ j : ℕ, ∀ g, Fixes g (padQ e) →
    (∀ X ∈ grid (twoOrThree q ^ j), E.auto g X = X) →
    ∀ P, f P = 0 → T.twist g P = P

def prec (u : Param) : ℕ := ⌊u.P ^ 210⌋₊

def Target (T : Twist E) (m : ℕ) (e : Pad q) (n : ℕ) (t : Pt → ℂ) : Prop :=
  t ∈ Sects E m 1 ∧ Covariant T.twist (padQ e) t ∧
  ∀ f ∈ Sects E m 1, Covariant T.twist ⊥ f →
    (∀ P, feeS E m 1 (.fin e) (f-t) P ≤ rad q ^ n) →
    LocalSplit T m e f

variable {T : Twist E} {e e' : Pad q} {f : Pt → ℂ}

lemma LocalSplit.transport (hk : T.Killed m) (hf : Covariant T.twist ⊥ f)
    {g : AutC} (hg : PadIso e e' g) (h : LocalSplit T m e' f) :
    LocalSplit T m e f := by
  obtain ⟨hfee, hs, j, hj⟩ := h
  refine ⟨fun P =>
    (hf.fee_twist (w := .fin e) (w' := .fin e') hk g P hg).symm.trans_le (hfee _), hs, j,
    fun σ hσ hfix P hp => T.twist_injective g ?_⟩
  rw [← T.twist_mul, show g * σ = (g * σ * g⁻¹) * g by group, T.twist_mul]
  apply hj
  · rw [← hg.map_padQ]
    rintro _ ⟨x,hx,rfl⟩
    change g (σ (g.symm (g x))) = g x
    rw [g.symm_apply_apply,hσ _ hx]
  · intro X hX
    have ht : E.auto g⁻¹ X ∈ grid (twoOrThree q ^ j) := by
      rw [mem_grid,← map_nsmul,mem_grid.mp hX,map_zero]
    rw [E.auto_mul,E.auto_mul,hfix _ ht,← E.auto_mul]
    simp
  · rw [hf g (fixes_bot g), hp, map_zero]

lemma Blocks.target [NeZero m] (B : Blocks T m e) (hk : T.Killed m) (b n : ℕ)
    (hb : rad q ^ b * E.slack (.fin e) ≤ 1)
    (hn : 1 + (B.depth + b + b) * B.N ≤ n) :
    ∃ t, Target T m e n t := by
  obtain ⟨t,ht,hcov,hfee,hprobe⟩ := B.template hk b hb
  refine ⟨t,ht.mem,hcov,fun f hf hcf ha => ⟨fun P =>
    (feeS_ultra _ _ _ _ _ t _).1.trans (max_le (hfee P) ((ha P).trans (rad_pow q n))),?_⟩⟩
  obtain ⟨R,hs,hclose,hu⟩ := Sects.split_near (w := .fin e) hf B.root ht.card B.radius_lt
    (fun _ _ h => (B.sep_root h).le) (by
      intro i
      obtain ⟨P,hP,h⟩ := hprobe i
      have he := (pow_le_pow_of_le_one (rad_pos q).le (rad_lt q).le hn).trans_lt h
      refine ⟨P,hP.le,probe_of_approx ?_ ((ha _).trans_lt he) ((ha P).trans_lt he)⟩
      rw [(feeS_eq_zero ..).mpr (ht.zero i)]
      exact (pow_pos (rad_pos q) _).trans he)
  refine ⟨⟨_,inferInstance,R,hs⟩, B.d,fun g hg hfix P hP => ?_⟩
  obtain ⟨i,rfl⟩ := (hs.eq_zero P).mp hP
  apply hu
  · rw [hcf g (fixes_bot g),hP,map_zero]
  · rw [← B.fixed_root hg hfix i,T.sub_twist]
    refine (rho_fin_transport g _ ?_).trans_lt (hclose i)
    exact hg.pad_norm (mem_defined.mp ((Defined E (padAlg e)).sub_mem
      (Defined.mono (alg_le_padAlg e) (hs.algebraic hcf.untwist i)) (B.root_padAlg i))).1

lemma targets (E : Geo) : ∀ᶠ u in large,
    ∀ (T : Twist E) (m : ℕ), 2 ≤ m → T.Killed m → Real.log m ≤ u.P ^ 103 →
      ∀ (q : Nat.Primes) (e : Pad q), ∃ t, Target T m e (prec u) t := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (max 2 (E.Cgeo : ℝ)) (by norm_num : (1:ℝ) < 2)
  filter_upwards [Param.tendsto_P.eventually (eventually_ge_atTop (b : ℝ))] with
    u hu T m hm hk hlog q e
  change (b : ℝ) ≤ u.P at hu
  have : NeZero m := ⟨by omega⟩
  obtain ⟨B,hB⟩ := exists_blocks T u e hm hk hlog
  apply B.target hk b
  · unfold rad
    rw [inv_pow,inv_mul_le_one₀ (pow_pos (Nat.cast_pos.mpr q.prop.pos) _)]
    exact ((E.slack_max _).trans hb.le).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast q.prop.two_le) _)
  · unfold Blocks.depth Blocks.N prec
    money only [hB,hu]

end Seed.Aux

end OAI.NumberTheory.ShaFiniteness
