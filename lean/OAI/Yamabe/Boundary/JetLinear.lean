module
public import OAI.Yamabe.Boundary.JetOperations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace OAI

/-!
# Linear jet matching

Operations on `MatchingJets`, i.e. agreement of the first k normal jets of H^m
germs on either or both sides of the seam. Agreement at order 0 means
pointwise equality. Tangential differentiation preserves agreement to
order k, normal differentiation shifts it.
-/

namespace Yamabe.Boundary.Jet

public section
open Manifolds Sobolev Filter

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m i k : ℕ} [HighOrder m]
  {s t : Side} {f g f' g' : TorusCylinder → E}

theorem coeff_eq_trace {a : Modes (Fin 4) E m}
    (ha : f =ᶠ[nb s] a.eval ∘ periodize) (hi : i < m) :
    coeff s f i = (TorusJet.traceL m i a).coef :=
  (coeff_congr ha i).trans (coeff_eval s a hi)

theorem SobolevGerm.coeff_mem (hf : SobolevGerm m s f) (hi : i < m) :
    WeightedSquareSummable (((m-i : ℕ) : ℝ) - 1/2) (coeff s f i) := by
  obtain ⟨a, ha⟩ := hf
  rw [coeff_eq_trace ha hi]
  exact (TorusJet.traceL m i a).mem

theorem SobolevGerm.match_side (hf : SobolevGerm m .both f) (s t : Side) (hk : k ≤ m) :
    MatchingJets m k s f t f := by
  refine ⟨hf.side s, hf.side t, hk, ?_⟩
  obtain ⟨a, ha⟩ := hf
  intro i hi
  rw [coeff_eq_trace (ha.filter_mono (nb_le_both s)) (hi.trans_le hk),
    coeff_eq_trace (ha.filter_mono (nb_le_both t)) (hi.trans_le hk)]

theorem SobolevGerm.sw (hf : SobolevGerm m s f) (y : UnitAddTorus (Fin 3)) :
    SmoothWithin 1 f (slab s) (0,y) :=
  at_zero hf.eventually_sw y

theorem MatchingJets.seam (h : MatchingJets m k s f t g) (hk : 0 < k)
    (y : UnitAddTorus (Fin 3)) : f (0,y) = g (0,y) := by
  rw [← h.left.synthesize_coeff_zero y, ← h.right.synthesize_coeff_zero y, h.agrees 0 hk]

omit [FiniteDimensional ℝ E] in
theorem match_one (hf : SobolevGerm m s f) (hg : SobolevGerm m t g)
    (h : ∀ y, f (0,y) = g (0,y)) : MatchingJets m 1 s f t g := by
  refine ⟨hf, hg, by have := high_order m; omega, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  rw [coeff_zero_order, coeff_zero_order, funext h]

omit [FiniteDimensional ℝ E] [HighOrder m] in
theorem MatchingJets.lower (h : MatchingJets m k s f t g)
    {m' : ℕ} [HighOrder m'] (hkm : k ≤ m') (hle : m' ≤ m) : MatchingJets m' k s f t g :=
  ⟨h.left.lower hle, h.right.lower hle, hkm, h.agrees⟩

omit [FiniteDimensional ℝ E] in
theorem coeff_zero (s : Side) (i : ℕ) : coeff s (0 : TorusCylinder → E) i = 0 := by
  ext
  simp [coeff, hartleyCoefficient]

theorem match_zero (s t : Side) (hk : k ≤ m) :
    MatchingJets m k s (0 : TorusCylinder → E) t 0 :=
  (sobolevGerm_zero m .both).match_side s t hk

theorem MatchingJets.add (h : MatchingJets m k s f t g) (h' : MatchingJets m k s f' t g') :
    MatchingJets m k s (fun z => f z + f' z) t (fun z => g z + g' z) := by
  refine ⟨h.left.add h'.left, h.right.add h'.right, h.le, fun i hi => ?_⟩
  have him := hi.trans_le h.le
  rw [h.left.coeff_add h'.left him, h.right.coeff_add h'.right him,
    h.agrees i hi, h'.agrees i hi]

theorem MatchingJets.clm (h : MatchingJets m k s f t g) (L : E →L[ℝ] F) :
    MatchingJets m k s (fun z => L (f z)) t (fun z => L (g z)) := by
  refine ⟨h.left.clm L, h.right.clm L, h.le, fun i hi => ?_⟩
  have him := hi.trans_le h.le
  rw [h.left.coeff_clm L him, h.right.coeff_clm L him, h.agrees i hi]

theorem SobolevGerm.neg (hf : SobolevGerm m s f) : SobolevGerm m s (fun z => - f z) :=
  hf.clm (-ContinuousLinearMap.id ℝ E)

theorem SobolevGerm.coeff_neg (hf : SobolevGerm m s f) (hi : i < m) :
    coeff s (fun z => - f z) i = - coeff s f i :=
  hf.coeff_clm (-ContinuousLinearMap.id ℝ E) hi

theorem MatchingJets.neg (h : MatchingJets m k s f t g) :
    MatchingJets m k s (fun z => - f z) t (fun z => - g z) :=
  h.clm (-ContinuousLinearMap.id ℝ E)

theorem SobolevGerm.sub (hf : SobolevGerm m s f) (hg : SobolevGerm m s g) :
    SobolevGerm m s (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem SobolevGerm.coeff_sub (hf : SobolevGerm m s f) (hg : SobolevGerm m s g) (hi : i < m) :
    coeff s (fun z => f z - g z) i = coeff s f i - coeff s g i := by
  simp only [sub_eq_add_neg]
  rw [hf.coeff_add hg.neg hi, hg.coeff_neg hi]

theorem MatchingJets.sub (h : MatchingJets m k s f t g) (h' : MatchingJets m k s f' t g') :
    MatchingJets m k s (fun z => f z - f' z) t (fun z => g z - g' z) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem SobolevGerm.const_smul (hf : SobolevGerm m s f) (r : ℝ) :
    SobolevGerm m s (fun z => r • f z) :=
  hf.clm (r • ContinuousLinearMap.id ℝ E)

theorem SobolevGerm.coeff_const_smul (hf : SobolevGerm m s f) (r : ℝ) (hi : i < m) :
    coeff s (fun z => r • f z) i = r • coeff s f i :=
  hf.coeff_clm (r • ContinuousLinearMap.id ℝ E) hi

theorem MatchingJets.const_smul (h : MatchingJets m k s f t g) (r : ℝ) :
    MatchingJets m k s (fun z => r • f z) t (fun z => r • g z) :=
  h.clm (r • ContinuousLinearMap.id ℝ E)

theorem MatchingJets.prodMk {f' g' : TorusCylinder → F}
    (h : MatchingJets m k s f t g) (h' : MatchingJets m k s f' t g') :
    MatchingJets m k s (fun z => (f z, f' z)) t (fun z => (g z, g' z)) := by
  refine ((h.clm (ContinuousLinearMap.inl ℝ E F)).add
    (h'.clm (ContinuousLinearMap.inr ℝ E F))).congr ?_ ?_
  all_goals
    refine Eventually.of_forall fun z => ?_
    ext <;> simp

theorem SobolevGerm.prodMk {g : TorusCylinder → F}
    (hf : SobolevGerm m s f) (hg : SobolevGerm m s g) :
    SobolevGerm m s (fun z => (f z, g z)) :=
  ((hf.match_self le_rfl).prodMk (hg.match_self le_rfl)).left

theorem SobolevGerm.coeff_prodMk {g : TorusCylinder → F}
    (hf : SobolevGerm m s f) (hg : SobolevGerm m s g) (hi : i < m) :
    coeff s (fun z => (f z, g z)) i = fun k => (coeff s f i k, coeff s g i k) := by
  funext k
  exact Prod.ext
    (congrFun ((hf.prodMk hg).coeff_clm (ContinuousLinearMap.fst ℝ E F) hi).symm k)
    (congrFun ((hf.prodMk hg).coeff_clm (ContinuousLinearMap.snd ℝ E F) hi).symm k)

theorem match_sum {ι : Type*} {u : Finset ι} {f g : ι → TorusCylinder → E}
    (hk : k ≤ m) (h : ∀ i ∈ u, MatchingJets m k s (f i) t (g i)) :
    MatchingJets m k s (fun z => ∑ i ∈ u, f i z) t (fun z => ∑ i ∈ u, g i z) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact match_zero s t hk
  | @insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem sobolevGerm_sum {ι : Type*} {u : Finset ι} {f : ι → TorusCylinder → E}
    (h : ∀ i ∈ u, SobolevGerm m s (f i)) :
    SobolevGerm m s (fun z => ∑ i ∈ u, f i z) :=
  (match_sum (u := u) (f := f) (g := f) le_rfl
    (fun i hi => (h i hi).match_self le_rfl)).left

theorem MatchingJets.dn (h : MatchingJets (m+1) (k+1) s f t g) :
    MatchingJets m k s (dn s f) t (dn t g) := by
  have hk := Nat.le_of_succ_le_succ h.le
  refine ⟨h.left.dn, h.right.dn, hk, fun i hi => ?_⟩
  have him := hi.trans_le hk
  rw [h.left.coeff_dn him, h.right.coeff_dn him]
  exact h.agrees _ (Nat.succ_lt_succ hi)

theorem MatchingJets.dt (h : MatchingJets (m+1) k s f t g) (hk : k ≤ m) (v : Fin 3 → ℝ) :
    MatchingJets m k s (dt s f v) t (dt t g v) := by
  refine ⟨h.left.dt v, h.right.dt v, hk, fun i hi => ?_⟩
  have him := hi.trans_le hk
  rw [h.left.coeff_dt v him, h.right.coeff_dt v him, h.agrees i hi]

theorem match_of_dn (hf : SobolevGerm (m+1) s f) (hg : SobolevGerm (m+1) t g)
    (he : ∀ y, f (0,y) = g (0,y)) (h : MatchingJets m k s (dn s f) t (dn t g)) :
    MatchingJets (m+1) (k+1) s f t g := by
  refine ⟨hf, hg, Nat.succ_le_succ h.le, ?_⟩
  rintro (_|i) hi
  · rw [coeff_zero_order, coeff_zero_order, funext he]
  · have hik := Nat.lt_of_succ_lt_succ hi
    have him := hik.trans_le h.le
    rw [← hf.coeff_dn him, ← hg.coeff_dn him]
    exact h.agrees _ hik

end

end Yamabe.Boundary.Jet

end OAI
