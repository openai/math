module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Game.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.LivesProj

/-!
## Existence and projection of minimizers

Existence on a rank lattice by taking limsup of near minimizers.
Projection: when the objective is built from negative pairings with
flags living on a complete sublattice D, the minimizer may be taken
in D as well, by projecting an indicator to the flag cone over D.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Set Topology

section
variable {p : Param} {L : Type*} [RankLat L]

lemma Submod.exists_min {f : L → ℝ} (hf : Submod f) (hc : Continuous f)
    (I : Seg L) (hb : BddBelow (f '' (I : Set L))) :
    ∃ x ∈ I, ∀ y ∈ I, f x ≤ f y := by
  let a := sInf (f '' (I : Set L))
  have lower (x) (h : x ∈ I) : a ≤ f x := csInf_le hb ⟨x, h, rfl⟩
  have ex (n : ℕ) : ∃ x ∈ I, f x ≤ a + (1/2)^(n+1) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt (I.coe_nonempty.image f)
      (show a < a + (1/2)^(n+1) by simp)
    exact ⟨x, hx, h.le⟩
  choose x hx hx' using ex
  let z : ℕ → ℕ → L := Nat.rec x (fun _ u n => x n ⊔ u (n+1))
  have hz (k n) : z k n ∈ I ∧ f (z k n) ≤ a + (1/2)^n := by
    induction k generalizing n with
    | zero =>
      refine ⟨hx n, (hx' n).trans ?_⟩
      exact add_le_add_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) _
    | succ k ih =>
      obtain ⟨hm, ht⟩ := ih (n+1)
      refine ⟨I.sup_mem (hx n) hm, ?_⟩
      change f (x n ⊔ z k (n+1)) ≤ _
      linarith [hx' n, lower _ (I.inf_mem (hx n) hm), hf (x n) (z k (n+1)),
        pow_succ (1/2 : ℝ) n]
  have mono (n) : Monotone (fun k => z k n) := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    induction k generalizing n with
    | zero => exact le_sup_left
    | succ k ih => exact sup_le_sup_left (ih _) _
  let y (n : ℕ) := ⨆ k, z k n
  have hy (n) : y n ∈ I :=
    ⟨le_iSup_of_le 0 (hz 0 n).1.1, iSup_le (fun k => (hz k n).1.2)⟩
  have anti : Antitone y :=
    antitone_nat_of_succ_le (fun n => iSup_le (fun k => le_iSup_of_le (k+1) le_sup_right))

  refine ⟨⨅ n, y n, ⟨le_iInf (fun n => (hy n).1), iInf_le_of_le 0 (hy 0).2⟩,
    fun u hu => le_trans ?_ (lower u hu)⟩
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1/2:ℝ) < 1)).const_add a
  rw [add_zero] at hp
  refine le_of_tendsto_of_tendsto' ((hc.tendsto _).comp (tendsto_atTop_iInf anti)) hp (fun n => ?_)
  exact le_of_tendsto' ((hc.tendsto _).comp (tendsto_atTop_iSup (mono n))) (fun k => (hz k n).2)

lemma Game.exists_opt (g : Game p L) (I : Seg L) (z : ℝ) (hc : Continuous (g.obj z)) :
    ∃ x, g.Opt I z x := by
  have hb : BddBelow (g.obj z '' (I : Set L)) := by
    refine ⟨Real.exp (K p * z) * g.a I.fst - g.b I.snd, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    unfold Game.obj
    gcongr
    · exact g.mono_a hx.1
    · exact g.mono_b hx.2
  obtain ⟨x,hx,h⟩ := Submod.exists_min (g.obj_sub z) hc I hb
  exact ⟨x, hx, fun hy => h _ hy⟩

end


section

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (D : CompleteSublattice L)

/-- Level projection of a cut. -/
def projCut (x : L) (t : ℝ) : L :=
  cut (livesProj D (indic x)) t

lemma projCut_mem {I : Seg L} (ha : I.fst ∈ D) (hb : I.snd ∈ D)
    {x : L} (hx : x ∈ I) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    projCut D x t ∈ I := by
  have l := cut_mono (livesProj_mono (X := F L) D (ind_mono hx.1)) t
  have r := cut_mono (livesProj_mono (X := F L) D (ind_mono hx.2)) t
  rw [livesProj_fixed _ (lives_indic.mpr ha), cut_ind_of_mem _ ht.1 ht.2] at l
  rw [livesProj_fixed _ (lives_indic.mpr hb), cut_ind_of_mem _ ht.1 ht.2] at r
  exact ⟨l,r⟩

/-- Test costs do not increase on average upon level projection. -/
structure ProjectsCost (f : L → ℝ) : Prop where
  cont : Continuous f
  int (x : L) : IntegrableOn (fun t => f (projCut D x t)) (Ioc 0 1)
  le (x : L) : (∫ t in Ioc (0 : ℝ) 1, f (projCut D x t)) ≤ f x

lemma projectsCost_pair {y : F L} (hy : Lives D y) :
    ProjectsCost D (fun x => -pair (indic x) y) := by
  let p (x : L) := livesProj D (indic x)
  have e (x : L) :
      layer (fun U => pair (ind U) y) (p x) =
        (Ioc 0 1).indicator (fun t => pair (indic (projCut D x t)) y) := by
    have hl := livesProj_mono (X := F L) D (inCap_ind x).1
    have hr := livesProj_mono (X := F L) D (inCap_ind x).2
    rw [livesProj_fixed (X := F L) D (lives_anchor (X := F L) D 0)] at hl
    rw [livesProj_fixed (X := F L) D (lives_anchor (X := F L) D 1)] at hr
    have cap : InCap 0 1 (p x) := ⟨hl, hr⟩
    ext t
    unfold layer
    split
    · rename_i ht
      rw [cap.cut_top ht, sub_self, indicator_of_notMem (fun h => ht.not_gt h.1)]
    · rename_i ht
      rw [sub_zero]
      rcases le_or_gt t 1 with h|h
      · rw [indicator_of_mem (show t ∈ Ioc 0 1 from ⟨not_le.mp ht, h⟩)]
        rfl
      · rw [cap.cut_bot h, indicator_of_notMem (fun hh => h.not_ge hh.2)]
        simp
  constructor
  · exact ((continuous_ind (X := F L)).pair continuous_const).neg
  · intro x
    have h := @integrable_layer_pair _ inferInstance _ (p x) y
    rw [e, integrable_indicator_iff measurableSet_Ioc] at h
    exact h.neg
  · intro x
    rw [integral_neg, ← integral_indicator measurableSet_Ioc, ← e, integral_layer_pair]
    exact neg_le_neg (livesProj_pair (X := F L) D (indic x) hy)

variable {D} {f g : L → ℝ}

lemma ProjectsCost.add (hf : ProjectsCost D f) (hg : ProjectsCost D g) :
    ProjectsCost D (fun x => f x + g x) := by
  refine ⟨hf.cont.add hg.cont, fun x => (hf.int x).add (hg.int x), fun x => ?_⟩
  rw [integral_add (hf.int x) (hg.int x)]
  exact add_le_add (hf.le x) (hg.le x)

lemma ProjectsCost.mul (hf : ProjectsCost D f) {c : ℝ} (hc : 0 ≤ c) :
    ProjectsCost D (fun x => c * f x) := by
  refine ⟨continuous_const.mul hf.cont, fun x => (hf.int x).const_mul c, fun x => ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf.le x) hc

open scoped BigOperators

lemma projectsCost_avg {ι : Type*} [Fintype ι] {f : ι → L → ℝ}
    (h : ∀ i, ProjectsCost D (f i)) : ProjectsCost D (fun x => 𝔼 i, f i x) := by
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  refine ProjectsCost.mul ?_ (by positivity)
  constructor
  · exact continuous_finsetSum _ (fun i _ => (h i).cont)
  · exact fun x => integrable_finsetSum _ (fun i _ => (h i).int x)
  · intro x
    rw [integral_finsetSum _ (fun i _ => (h i).int x)]
    exact Finset.sum_le_sum (fun i _ => (h i).le x)

lemma Game.exists_opt_mem {p : Param} (g : Game p L) (I : Seg L) (z : ℝ)
    (hp : ProjectsCost D (g.obj z)) (ha : I.fst ∈ D) (hb : I.snd ∈ D) :
    ∃ x ∈ D, g.Opt I z x := by
  obtain ⟨x, hx⟩ := g.exists_opt I z hp.cont
  obtain ⟨t, ht, h⟩ := exists_le_setAverage (by simp) (by simp) (hp.int x)
  simp [setAverage_eq] at h
  exact ⟨projCut D x t, livesProj_lives D (indic x) t, projCut_mem D ha hb hx.mem ht,
    fun hy => h.trans ((hp.le x).trans (hx.le hy))⟩

end

end OAI.NumberTheory.ShaFiniteness.Thermal
