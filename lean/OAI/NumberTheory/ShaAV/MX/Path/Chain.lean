module

public import OAI.NumberTheory.ShaAV.MX.Path.Kit
public import OAI.NumberTheory.ShaAV.MX.Path.Change
import OAI.NumberTheory.ShaAV.MX.Path.Center

/-!
# Path decomposition

Summing chart axes is a unipotent change of parameters at zero. If an arc
has all velocity components nonzero, the resulting axis reparametrizations
are invertible. To avoid zero velocities, write a general arc as a sum of two
in good position.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV.MX.Path

variable {X : AV} (p : X.Params)

private def axes : X.Arc (Fin X.g) :=
  ∑ i, (p.axis i).rename (fun _ => i)

private lemma base_sum {σ ι : Type} (s : Finset ι) (y : ι → X.Arc σ) :
    (∑ i ∈ s, y i).base = ∑ i ∈ s, (y i).base :=
  map_sum (X.infBase _) y s

attribute [local simp] base_sum

private lemma axes_base : (axes p).base = 0 := by
  simp [axes]

private def move := p.evalInf (axes p)

private def lin {σ : Type} (i : Fin X.g) (j : σ) (y : X.Arc σ) :=
  coeff (Finsupp.single j 1) (p.evalInf y i)

private lemma lin_sum {σ ι : Type} {y : ι → X.Arc σ} (hy : ∀ t, (y t).base = 0)
    (i j) (s : Finset ι) :
    lin p i j (∑ t ∈ s, y t) = ∑ t ∈ s, lin p i j (y t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lin, p.lin_center_zero]
  | @insert t s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    exact p.lin_center_add (hy t) (by simp [hy]) i j


variable [SmoothKit]

private lemma eval_axis (i j : Fin X.g) :
    p.evalInf (p.axis i) j = if j = i then MvPowerSeries.X () else 0 := by
  have h : HasSubst (fun j => if j = i then MvPowerSeries.X (R := ℂ) () else 0) :=
    hasSubst_of_constantCoeff_zero (by intro; split <;> simp)
  rw [AV.Params.axis, p.evalInf_subst _ h, p.evalInf_arc_zero, subst_X h]

private lemma unip : Unipotent (move p) where
  cc := p.cc_center (axes_base p)
  lin i j := by
    change lin p i j (axes p) = _
    rw [axes, lin_sum p (by simp), Finset.sum_eq_single i]
    · rw [lin, p.evalInf_rename, eval_axis, if_pos rfl, rename_X]
    · intro t _ h
      rw [lin, p.evalInf_rename, eval_axis, if_neg (Ne.symm h), map_zero, map_zero]
    · simp

variable [PathKit] {K : Amb} [NumberField K] (hX : X.Defined K) (hp : p.Defined K)
variable {y : X.Arc Unit}

include hX hp

private lemma round (hy : y.base = 0) (ha : y.Adm K) (hne : ∀ i, lin p i () y ≠ 0) :
    ∃ c : Fin X.g → Change K, ∑ i, (p.axis i).subst (c i).var = y := by
  let a i := subst (p.evalInf y) (revert (move p) i)
  have ht := p.hs_center hy
  have hs : HasSubst a := by simpa [a] using (unip p).revert.hasSubst.comp ht
  have hl (i) : coeff (Finsupp.single () 1) (a i) ≠ 0 := by
    unfold a
    rw [coeff_single_subst (p.cc_center hy)]
    simpa [lin, (unip p).revert.lin, coeff_X, Finsupp.single_left_inj] using hne i
  have hm (i) : Adm K (move p i) :=
    p.adm_evalInf hp (PV.Inf.adm_sum hX (fun j _ => (p.adm_axis hX hp j).rename _)) i
  have hb (i) : Adm K (a i) :=
    (AdmKit.revert (unip p) hm i).subst ht (p.adm_evalInf hp ha)
  choose c hc using fun i =>
    Change.exists_change (hb i) (hs.const_coeff i).eq_zero (hl i)
  refine ⟨c, ?_⟩
  trans (axes p).subst a
  · rw [axes, PV.Inf.sum_subst]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, PV.Inf.subst_rename _ _ hs]
    rfl
  refine p.ext_center (axes_base p) hy fun i => ?_
  rw [p.evalInf_subst _ hs]
  change subst _ (move p i) = _
  rw [← subst_comp_subst_apply (unip p).revert.hasSubst ht,
    (unip p).subst_revert_left, subst_X ht]

private lemma rounds (hy : y.base = 0) (ha : y.Adm K) :
    ∃ c : Bool × Fin X.g → Change K, ∑ i, (p.axis i.2).subst (c i).var = y := by
  have h (i) : ∃ c : ℂ, c ∈ K ∧ c ≠ 0 ∧ c ≠ lin p i () y := by
    by_cases t : 1 = lin p i () y
    · exact ⟨2, ofNat_mem K _, by norm_num, by rw [← t]; norm_num⟩
    · exact ⟨1, K.one_mem, one_ne_zero, t⟩
  choose c hc hn ht using h
  let a i := c i • MvPowerSeries.X (R := ℂ) ()
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero (by simp [a])
  let z := (p.arc 0).subst a
  have hz : z.base = 0 := by simp [z]
  have hz' : (y-z).base = 0 := by simp [hy, hz]
  have hzA : z.Adm K := (p.adm_arc hX hp hX.rat_zero p.reg_zero).subst hs
    (fun i => (Adm.X _).smul (hc i))
  have hl (i) : lin p i () z = c i := by
    rw [lin, p.evalInf_subst _ hs, p.evalInf_arc_zero, subst_X hs]
    simp only [a, map_smul, coeff_X, if_pos, smul_eq_mul, mul_one]
  have hl' (i) : lin p i () (y-z) ≠ 0 := by
    intro hi
    apply ht i
    have he : lin p i () (y-z+z) = lin p i () (y-z) + lin p i () z :=
      p.lin_center_add hz' hz i ()
    rwa [sub_add_cancel, hi, zero_add, hl, eq_comm] at he
  obtain ⟨f,hf⟩ := round p hX hp hz hzA (fun i => by rw [hl]; exact hn i)
  obtain ⟨g,hg⟩ := round p hX hp hz' (ha.sub hzA hX) hl'
  refine ⟨fun i => cond i.1 (g i.2) (f i.2), ?_⟩
  simp [Fintype.sum_prod_type, hf, hg]

lemma exists_chain (hy : y.base = 0) (ha : y.Adm K) :
    ∃ b : ℕ → { z : X.Arc Unit // z.base = 0 ∧ z.Adm K },
      (b 0).1 = 0 ∧ (b (2 * X.g)).1 = y ∧
      ∀ i < 2 * X.g, ∃ j, ∃ c : Change K,
        (b (i+1)).1 = (b i).1 + (p.axis j).subst c.var := by
  obtain ⟨c,hc⟩ := rounds p hX hp hy ha
  let e : Fin (2 * X.g) ≃ Bool × Fin X.g := (Fintype.equivFinOfCardEq (by simp)).symm
  let f (i : Bool × Fin X.g) := (p.axis i.2).subst (c i).var
  let a i := if h : i < 2 * X.g then f (e ⟨i,h⟩) else 0
  have hbase (i) : (a i).base = 0 := by unfold a; split <;> simp [f]
  have had (i) : (a i).Adm K := by
    unfold a
    split
    · exact (p.adm_axis hX hp _).subst (c _).hs (c _).adm
    · exact PV.Inf.adm_zero hX
  refine ⟨fun n => ⟨∑ i ∈ Finset.range n, a i, by simp [hbase],
    PV.Inf.adm_sum hX (fun i _ => had i)⟩, by simp, ?_, fun i hi => ?_⟩
  · dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [a] using (e.sum_comp f).trans hc
  · refine ⟨(e ⟨i,hi⟩).2, c (e ⟨i,hi⟩), ?_⟩
    simp [Finset.sum_range_succ, a, hi, f]

end SAV.MX.Path
