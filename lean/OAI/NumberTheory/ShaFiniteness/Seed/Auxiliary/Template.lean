module
public import OAI.NumberTheory.ShaFiniteness.Seed.Auxiliary.Roots
public import OAI.NumberTheory.ShaFiniteness.Section.Twist
public import OAI.NumberTheory.ShaFiniteness.Section.Balance
public import OAI.NumberTheory.ShaFiniteness.Adelic.Covariant

/-!
# Template sections

Use delta distribution to estimate unit cost and probe cost with
a constant loss per block (not per root).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

namespace Seed.Aux.Blocks

variable {E : Geo} {T : Twist E} {q : Nat.Primes} {e : Pad q} {m : ℕ} (B : Blocks T m e)


private lemma raw [NeZero m] (hk : T.Killed m) :
    ∃ f, SplitS E m 1 f B.root ∧ Covariant T.twist (padQ e) f := by
  obtain ⟨P,hp,ha⟩ := B.avoid
  obtain ⟨f,hf,h⟩ := SplitS.exists_normalized E m 1 B.root
    (by rw [mul_one,B.card]) B.inj_root B.sum_root P ha
  refine ⟨f,hf,covariant_iff_conj.mpr fun g hg =>
    hf.unique (Sects.conj_twist hf.mem hk g) (fun x => ?_) (P := P) (by simp [h]) ?_⟩
  · obtain ⟨y,hy⟩ := B.twist_root hg.inv x
    rw [conjFn,← hy,hf.zero,map_zero]
  · rw [conjFn,hp _ hg.inv,h,map_one]

private lemma factor {f} (hf : SplitS E m 1 f B.root) (b : ℕ) :
    ∃ c > 0, ∀ P, feeS E m 1 (.fin e) f P =
      c * ∏ i, (rad q ^ b * E.delta (.fin e) (B.k i • (P - B.C i))) := by
  obtain ⟨c,hc,h⟩ := hf.factor (.fin e)
  choose D _ _ hD using fun i => delta_distribution E (B.k i)
  have pos : 0 < ∏ i, (rad q ^ b * Real.exp (D i (.fin e))) :=
    Finset.prod_pos fun _ _ => mul_pos (pow_pos (rad_pos q) _) (Real.exp_pos _)
  refine ⟨_,div_pos hc pos,fun P => ?_⟩
  simp_rw [hD, ← mul_assoc]
  rw [Finset.prod_mul_distrib (f := fun i => rad q ^ b * Real.exp (D i (.fin e))),
    ← mul_assoc, div_mul_cancel₀ _ pos.ne',h,Fintype.prod_sigma]
  simp [root,sub_sub]

private lemma scale {c : ℝ} (hc : 0 < c) (e : Pad q) :
    ∃ a ∈ padQ e, a ≠ 0 ∧ rad q < (World.fin e).v a * c ∧ (World.fin e).v a * c ≤ 1 := by
  have hq : 1 < (q.val : ℝ) := by exact_mod_cast q.prop.one_lt
  obtain ⟨n,h1,h2⟩ := exists_mem_Ioc_zpow hc hq
  refine ⟨(q.val : ℂ) ^ (n+1), mem_iff_fixed.mpr (by intros; simp),
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr q.prop.ne_zero), ?_⟩
  rw [map_zpow₀, World.v_p, inv_zpow]
  refine ⟨(lt_inv_mul_iff₀ (zpow_pos (by linarith) _)).mpr ?_,
    (inv_mul_le_one₀ (zpow_pos (by linarith) _)).mpr h2⟩
  rwa [rad,zpow_add_one₀ (by linarith),mul_assoc,mul_inv_cancel₀ (by linarith),mul_one]

lemma template [NeZero m] (hk : T.Killed m) (b : ℕ)
    (hb : rad q ^ b * E.slack (.fin e) ≤ 1) :
    ∃ f, SplitS E m 1 f B.root ∧ Covariant T.twist (padQ e) f ∧
      (∀ P, feeS E m 1 (.fin e) f P ≤ 1) ∧
      ∀ x, ∃ P, E.rho (.fin e) (P - B.root x) = B.radius ∧
        rad q ^ (1 + (B.depth + b + b) * B.N) < feeS E m 1 (.fin e) f P := by
  obtain ⟨f,hf,hcov⟩ := B.raw hk
  obtain ⟨c,hc,h⟩ := B.factor hf b
  obtain ⟨a,ha,ne,hlt,hle⟩ := scale hc e
  have pos := (rad_pos q).trans hlt
  refine ⟨_,hf.smul ne,hcov.smul ha,fun P => ?_,fun x => ?_⟩
  · rw [feeS_smul,h,← mul_assoc]
    refine le_trans (mul_le_of_le_one_right pos.le
      (Finset.prod_le_one₀ (fun _ _ => mul_nonneg (pow_pos (rad_pos q) b).le (E.delta_nonneg ..))
        (fun i _ => ?_))) hle
    mist only [hb,rad_pos q]
  · obtain ⟨Y,-,hy⟩ := B.offset
    let P := B.root x + Y
    have hp : E.rho (.fin e) (P - B.root x) = B.radius := by simpa [P]
    refine ⟨P,hp,?_⟩
    rw [feeS_smul,h,← mul_assoc,pow_add,pow_one]
    refine mul_lt_mul hlt ?_ (pow_pos (rad_pos q) _) pos.le
    rw [pow_mul,N,← Finset.card_univ,← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => (pow_pos (rad_pos q) _).le) (fun i _ => ?_)
    have hpi := B.probe hp i
    unfold radius at hpi
    rw [pow_add,pow_add]
    mist only [hpi,hb,rad_pos q]

end Seed.Aux.Blocks

end OAI.NumberTheory.ShaFiniteness
