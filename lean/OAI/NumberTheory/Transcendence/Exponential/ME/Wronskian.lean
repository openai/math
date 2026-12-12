module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Order
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-! # An automorphic Wronskian with order bounds

Let H be a finite-dimensional ℂ-space of functions, holomorphic on ℍ,
stable under level-one slash of a fixed weight k. Assume log-q growth
(in the precise sense of `LogQ`). Such spaces can be used, instead of
connection ranks on the modular curve, to obstruct simultaneous vanishing.

We get a nonzero modular form: the 12th power of the Wronskian of any
basis of H. At any place where an r-dimensional subspace vanishes
through many orders, so does each of r columns of the determinant
(in an adapted basis), hence we gain a factor r in the vanishing
of the form. This works also at the cusp.

Main output here: `exists_automorphic_wronskian`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

open Module

section Iteration

variable (k : ℤ)

/-- Weight after i Serre differentiations. -/
def iterWeight (i : ℕ) : ℤ := k + 2 * i

/-- Iterated Serre derivative. -/
def iter : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
| 0 => id
| i+1 => fun f => serreDerivative (iterWeight k i) (iter i f)

lemma iter_zero (f : ℍ → ℂ) : iter k 0 f = f := rfl

lemma iter_succ (i : ℕ) (f : ℍ → ℂ) :
    iter k (i+1) f = serreDerivative (iterWeight k i) (iter k i f) := rfl

variable {f g : ℍ → ℂ}

lemma holo_iter (hf : MDiff f) (i : ℕ) : MDiff (iter k i f) := by
  induction i with
  | zero => exact hf
  | succ i ih => exact serreDerivative_mdifferentiable _ ih

lemma iter_add (hf : MDiff f) (hg : MDiff g) (i : ℕ) :
    iter k i (f + g) = iter k i f + iter k i g := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ, ih, serreDerivative_add _ (holo_iter k hf i) (holo_iter k hg i)]
    rfl

lemma iter_smul (c : ℂ) (hf : MDiff f) (i : ℕ) :
    iter k i (c • f) = c • iter k i f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ, ih, serreDerivative_smul _ _ (holo_iter k hf i)]
    rfl

lemma vanish_iter {v : Option ℍ} {N : ℕ} (hf : Vanish v N f) (i : ℕ) :
    Vanish v (N-i) (iter k i f) := by
  induction i with
  | zero => exact hf
  | succ i ih => rw [iter_succ, ← Nat.sub_sub]; exact ih.serre _

lemma iter_sum {ι : Type} (s : Finset ι) (F : ι → ℍ → ℂ) (hF : ∀ j, MDiff (F j)) (i : ℕ) :
    iter k i (∑ j ∈ s, F j) = ∑ j ∈ s, iter k i (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using iter_smul k 0 (f := 0) mdifferentiable_const i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, iter_add _ (hF a) (.sum (fun j _ => hF j)), ih, Finset.sum_insert ha]

lemma iter_sum_smul {ι : Type} [Fintype ι] (F : ι → ℍ → ℂ) (hF : ∀ j, MDiff (F j)) (x : ι → ℂ) (i : ℕ) :
    iter k i (∑ j, x j • F j) = ∑ j, x j • iter k i (F j) := by
  rw [iter_sum _ _ _ (fun j => (hF j).const_smul _)]
  exact Finset.sum_congr rfl fun j _ => iter_smul _ _ (hF j) _

lemma slash_iter (hf : MDiff f) (γ : SL(2, ℤ)) (i : ℕ) :
    iter k i f ∣[iterWeight k i] γ = iter k i (f ∣[k] γ) := by
  induction i with
  | zero => simp only [iter_zero, iterWeight, Nat.cast_zero, mul_zero, add_zero]
  | succ i ih =>
    rw [iter_succ, show iterWeight k (i+1) = iterWeight k i + 2 by simp [iterWeight]; ring,
      serreDerivative_slash_equivariant (holo_iter k hf i), ih, iter_succ]

end Iteration

section Nonvanishing

variable (k : ℤ) {n : ℕ}

/-- Uniqueness for an order-n equation written in Serre derivatives.
If the first n iterates vanish at a regular point they successively
vanish to arbitrarily high order there. -/
private lemma ode_zero (a : Fin (n + 1) → ℍ → ℂ) (ha : ∀ i, MDiff (a i)) (z : ℍ)
    (hz : a (Fin.last n) z ≠ 0) (f : ℍ → ℂ) (hf : MDiff f)
    (he : ∑ i : Fin (n + 1), a i * iter k i f = 0)
    (hini : ∀ i : Fin n, iter k i.castSucc f z = 0) :
    f = 0 := by
  suffices hh : ∀ r : ℕ, ∀ i : Fin (n + 1), r ≤ ord z (iter k i f) from
    (ord_eq_top hf).mp (ENat.eq_top_iff_forall_ge.mpr fun r => hh r 0)
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hlo (j : Fin n) : (r.succ : ℕ∞) ≤ ord z (iter k j.castSucc f) := by
      rw [← ord_serre (iterWeight k j.castSucc) (holo_iter k hf _) (hini _), Nat.cast_succ]
      exact add_le_add (ih j.succ) le_rfl
    have hsum : Vanish (some z) r.succ (∑ j : Fin n, a j.castSucc * iter k j.castSucc f) := by
      refine .sum _ _ (fun j => ⟨(ha _).mul (holo_iter k hf _), ?_⟩)
      rw [ord_mul (ha _) (holo_iter k hf _)]
      exact (hlo j).trans le_add_self
    intro i
    refine Fin.lastCases ?_ hlo i
    rw [Fin.sum_univ_castSucc, ← neg_eq_iff_add_eq_zero] at he
    have hv := hsum.smul (-1)
    rw [neg_one_smul, he] at hv
    have hv' := hv.2
    rw [ord_mul (ha _) (holo_iter k hf _), (ord_eq_zero (ha _)).mpr hz, zero_add] at hv'
    exact hv'

/-- Rows: successive Serre derivatives (in weights k + 2i).
Columns: functions fⱼ. -/
def wrMat (f : Fin n → ℍ → ℂ) : Matrix (Fin n) (Fin n) (ℍ → ℂ) :=
  Matrix.of fun i j => iter k i (f j)

/-- Wronskian in starting weight k. -/
def wr (f : Fin n → ℍ → ℂ) : ℍ → ℂ := (wrMat k f).det

lemma wr_apply (f : Fin n → ℍ → ℂ) (z : ℍ) :
    wr k f z = (Matrix.of fun i j : Fin n => iter k i (f j) z).det :=
  (Pi.evalRingHom (fun _ => ℂ) z).map_det (wrMat k f)

private lemma wr_adjugate_holo (f : Fin (n + 1) → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (i j : Fin (n + 1)) : MDiff ((wrMat k f).adjugate i j) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  let M := (wrMat k f).submatrix j.succAbove i.succAbove
  have hM (i j : Fin n) : Vanish (some UpperHalfPlane.I) 0 (M i j) :=
    ⟨holo_iter k (hf _) _, by simp⟩
  have hneg : MDiff (-1 : ℍ → ℂ) := (show MDiff (1 : ℍ → ℂ) from mdifferentiable_const).neg
  exact (hneg.pow _).mul (Vanish.det M (fun _ => 0) hM).1

private lemma wr_adjugate_eq (f : Fin n → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (hw : wr k f = 0) (x : Fin n → ℂ) (j : Fin n) :
    ∑ i : Fin n, (wrMat k f).adjugate j i * iter k i (∑ a, x a • f a) = 0 := by
  let M := wrMat k f
  let y : Fin n → ℍ → ℂ := fun a _ => x a
  have hcomb (i : Fin n) : iter k i (∑ a, x a • f a) = M.mulVec y i := by
    rw [iter_sum_smul k f hf]
    exact Finset.sum_congr rfl (fun a _ => mul_comm (y a) (M i a))
  simp_rw [hcomb]
  change M.adjugate.mulVec (M.mulVec y) j = 0
  change M.det = 0 at hw
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hw, zero_smul, Matrix.zero_mulVec]
  rfl

/-- Nonvanishing criterion. If the Wronskian vanishes, take an ordinary
point of a shorter Wronskian. The adjugate supplies an ODE regular there;
a kernel vector at the point conflicts with uniqueness. -/
theorem wr_ne_zero (f : Fin n → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (hli : LinearIndependent ℂ f) : wr k f ≠ 0 := by
  induction n with
  | zero => simp [wr]
  | succ n ih =>
    intro hw
    let a := (wrMat k f).adjugate (Fin.last n)
    have ha : a (Fin.last n) ≠ 0 := by
      dsimp only [a]
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
        (show Even (_ + _) from ⟨_, rfl⟩).neg_one_pow, one_mul]
      exact ih (f ∘ Fin.castSucc) (fun i => hf _) (hli.comp _ (Fin.castSucc_injective n))
    obtain ⟨z, hz⟩ : ∃ z, a (Fin.last n) z ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    have hwz : wr k f z = 0 := congrFun hw z
    rw [wr_apply] at hwz
    obtain ⟨x, hx, hxz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hwz
    apply hx
    refine funext (Fintype.linearIndependent_iff.mp hli x ?_)
    refine ode_zero k a (wr_adjugate_holo k f hf _) z hz _
      (.sum (fun j _ => (hf j).const_smul _)) (wr_adjugate_eq k f hf hw _ _) (fun i => ?_)
    rw [iter_sum_smul _ _ hf, Finset.sum_apply]
    refine Eq.trans ?_ (congrFun hxz i.castSucc)
    exact Finset.sum_congr rfl (fun j _ => mul_comm (x j) _)

end Nonvanishing

section Covariance

variable (k : ℤ) {n : ℕ}

/-- Weight of the Wronskian of n functions in weight k:
`k n + n(n-1)`. -/
def wrWeight (n : ℕ) : ℤ := ∑ i : Fin n, iterWeight k i

lemma wrWeight_eq (n : ℕ) : wrWeight k n = (k + n - 1) * n := by
  induction n with
  | zero => simp [wrWeight]
  | succ n ih =>
    rw [wrWeight, Fin.sum_univ_castSucc]
    change wrWeight k n + iterWeight k n = _
    rw [ih, iterWeight, Nat.cast_succ]
    ring

lemma slash_wr (f : Fin n → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (γ : SL(2, ℤ)) :
    wr k f ∣[wrWeight k n] γ = wr k (fun j => f j ∣[k] γ) := by
  ext z
  let v (i : Fin n) := denom γ z ^ (-iterWeight k i)
  have hp (s : Finset (Fin n)) :
      ∏ i ∈ s, v i = denom γ z ^ (-∑ i ∈ s, iterWeight k i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, neg_add, zpow_add₀ (denom_ne_zero γ z), ih]
  rw [SL_slash_apply, wrWeight, ← hp, wr_apply, wr_apply, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  change denom γ z ^ (-iterWeight k i) * iter k i (f j) (γ • z) = iter k i (f j ∣[k] γ) z
  rw [mul_comm, ← SL_slash_apply, slash_iter _ (hf j)]

variable {H : Submodule ℂ (ℍ → ℂ)}

lemma wr_basis (b : Basis (Fin n) ℂ H) (hb : ∀ i, MDiff (b i).val)
    (f : Fin n → ℍ → ℂ) (hf : ∀ i, f i ∈ H) :
    ∃ c : ℂ, wr k f = c • wr k (fun j => b j) := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => b.repr ⟨f j, hf j⟩ i
  have hj (j : Fin n) : f j = ∑ a, M a j • (b a).val := by
    have hh := congrArg H.subtype (b.sum_repr ⟨f j, hf j⟩)
    rw [map_sum] at hh
    exact hh.symm
  refine ⟨M.det, ?_⟩
  ext z
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, wr_apply, wr_apply, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, hj j, iter_sum_smul _ _ hb, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm (M a j) _

end Covariance

section Character

lemma slash_pow (f : ℍ → ℂ) (w : ℤ) (n : ℕ) (γ : SL(2, ℤ)) :
    (f ^ n) ∣[(n : ℤ) * w] γ = (f ∣[w] γ) ^ n := by
  ext z
  rw [SL_slash_apply, Pi.pow_apply, Pi.pow_apply, SL_slash_apply, mul_pow,
    mul_comm (n : ℤ), ← neg_mul, zpow_mul, zpow_natCast]

open ModularGroup

/-- Remove a slash eigencharacter by taking a 12th power. -/
lemma kill_character (f : ℍ → ℂ) (w : ℤ) (hf : f ≠ 0)
    (he : ∀ γ : SL(2, ℤ), ∃ c : ℂ, f ∣[w] γ = c • f) :
    ∀ γ : SL(2, ℤ), (f ^ 12) ∣[12 * w] γ = f ^ 12 := by
  have aux (γ : SL(2, ℤ)) (hγ : γ ^ 12 = 1) :
      (f ^ 12) ∣[12 * w] γ = f ^ 12 := by
    obtain ⟨c, hc⟩ := he γ
    have hc' (i : ℕ) : f ∣[w] (γ ^ i) = (c ^ i) • f := by
      induction i with
      | zero => rw [pow_zero, pow_zero, SlashAction.slash_one, one_smul]
      | succ i ih => rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hc,
                          pow_succ, smul_smul]
    have hc12 : c ^ 12 = 1 :=
      smul_left_injective ℂ hf (by
        change (c ^ 12) • f = (1 : ℂ) • f
        rw [← hc', hγ, SlashAction.slash_one, one_smul])
    change (f ^ 12) ∣[((12 : ℕ) : ℤ) * w] γ = _
    rw [slash_pow, hc]
    ext z
    rw [Pi.pow_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow, hc12, one_mul]
  have hs := aux S (by
    rw [show 12 = 4 * 3 from rfl, pow_mul, show S ^ 4 = 1 by decide +kernel, one_pow])
  have hst := aux (S*T) (by
    rw [show 12 = 6 * 2 from rfl, pow_mul, show (S*T)^6 = 1 by decide +kernel, one_pow])
  rw [SlashAction.slash_mul, hs] at hst
  exact SlashInvariantForm.slash_action_generators_SL2Z hs hst

end Character

section Multiplicity

/-- Extend a linearly independent family and reindex the extension by
the old basis index type. -/
private lemma adapted_basis {V α β : Type} [AddCommGroup V] [Module ℂ V]
    (b : Basis α ℂ V) (x : β → V) (hli : LinearIndependent ℂ x) :
    ∃ (b' : Basis α ℂ V) (j : β ↪ α), ∀ i, b' (j i) = x i := by
  let ext := Basis.extend hli.linearIndepOn_id
  let e := ext.indexEquiv b
  let J (i : β) : ↥(hli.linearIndepOn_id.extend (Set.subset_univ _)) :=
    ⟨x i, hli.linearIndepOn_id.subset_extend _ ⟨i, rfl⟩⟩
  have hinj : Function.Injective J := fun _ _ h => hli.injective (congrArg Subtype.val h)
  refine ⟨ext.reindex e, ⟨e ∘ J, e.injective.comp hinj⟩, fun i => ?_⟩
  change (ext.reindex e) (e (J i)) = _
  rw [Basis.reindex_apply, e.symm_apply_apply]
  exact Basis.extend_apply_self _ _

variable {H : Submodule ℂ (ℍ → ℂ)}

lemma LogQ.wr (k : ℤ) {n : ℕ} (f : Fin n → ℍ → ℂ) (h : ∀ j, LogQ 0 (f j)) :
    LogQ 0 (wr k f) := by
  have he := Vanish.det (v := none) (wrMat k f) (fun _ => 0) (fun i j => by
    have h0 : Vanish none 0 (f j) := h j
    simpa only [Nat.zero_sub] using! vanish_iter k h0 i)
  rw [Finset.sum_const_zero] at he
  exact he

lemma vanish_wr (k : ℤ) (h : ∀ f ∈ H, LogQ 0 f)
    {n : ℕ} (b : Basis (Fin n) ℂ H)
    (v : Option ℍ) (N r : ℕ) (x : Fin r → H) (hli : LinearIndependent ℂ x)
    (hv : ∀ i, Vanish v N (x i)) :
    Vanish v (r * (N - n)) (wr k (fun i => b i)) := by
  obtain ⟨b', j, he⟩ := adapted_basis b x hli
  obtain ⟨c, hc⟩ := wr_basis k b' (fun i => (h _ (b' i).property).holo)
    (fun i => b i) (fun i => (b i).property)
  rw [hc]
  apply Vanish.smul
  let s := Finset.univ.map j
  let d (a : Fin n) := if a ∈ s then N - n else 0
  have hs : s.card = r := by rw [show s = Finset.univ.map j from rfl, Finset.card_map]; simp
  have hd : ∑ a, d a = r * (N - n) := by simp [d, hs]
  rw [← hd]
  refine Vanish.det (wrMat k (fun i => b' i)) d ?_
  intro i a
  change Vanish v (if a ∈ s then N - n else 0) (iter k i (b' a))
  split
  · rename_i ha
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp ha
    rw [he]
    exact (vanish_iter k (hv u) i).of_le (Nat.sub_le_sub_left i.isLt.le _)
  · exact (vanish_iter k (.of_log v (h _ (b' a).property)) i).of_le (Nat.zero_le _)

end Multiplicity

/-- Wronskian construction including all multiplicity bounds. -/
theorem exists_automorphic_wronskian (k : ℤ)
    (H : Submodule ℂ (ℍ → ℂ)) [FiniteDimensional ℂ H]
    (h : ∀ f ∈ H, LogQ 0 f)
    (hs : ∀ f ∈ H, ∀ γ : SL(2, ℤ), f ∣[k] γ ∈ H) :
    ∃ F : ModularForm 𝒮ℒ (12 * wrWeight k (finrank ℂ H)), F ≠ 0 ∧
      ∀ (v : Option ℍ) (N r : ℕ) (x : Fin r → H), LinearIndependent ℂ x →
        (∀ i, Vanish v N (x i)) → Vanish v (12 * (r * (N - finrank ℂ H))) F := by
  let b := finBasis ℂ H
  let f := fun i => (b i).val
  have hf (i) : MDiff (f i) := (h _ (b i).property).holo
  have hn := wr_ne_zero k f hf (b.linearIndependent.map' H.subtype H.ker_subtype)
  have hslash := kill_character (wr k f) (wrWeight k (finrank ℂ H)) hn (fun γ => by
    rw [slash_wr k f hf]
    exact wr_basis k b hf _ (fun i => hs _ (b i).property γ))
  have hlog : Vanish none 0 (wr k f) := LogQ.wr k f (fun i => h _ (b i).property)
  refine ⟨ofLogQ ((wr k f) ^ 12) (hlog.pow 12) hslash, ?_, ?_⟩
  · intro he
    exact (pow_ne_zero_iff (by decide : (12 : ℕ) ≠ 0)).mpr hn (congrArg DFunLike.coe he)
  · intro v N r x hli hv
    rw [mul_comm]
    exact (vanish_wr k h b v N r x hli hv).pow 12

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
