module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionUnit

/-!
# Balancing

Adapted in part from OAI.NumberTheory.Transcendence.Schanuel.GridAction.Balance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Mirror

section Exchange
open Equiv

/-- Swap the first blocks of two pairs. -/
def jig (ι κ ν : Type) : Perm ((ι ⊕ κ) ⊕ (ι ⊕ ν)) :=
  (sumSumSumComm ..).trans (((sumComm ι ι).sumCongr (Equiv.refl _)).trans (sumSumSumComm ..))

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
  {ι κ ν μ : Type} [Finite ι] [Finite κ] [Finite ν] [Finite μ]

lemma inj [GradeLaw] {x x' : StateSpace A t ι} {y y' : StateSpace A t κ}
    (h : tensor x y = tensor x' y') : x = x' ∧ y = y' :=
  ⟨by simpa only [gradeQ_tensor] using congrArg gradeQ h,
    by simpa only [gradeK_tensor] using congrArg gradeK h⟩

variable [TensorFacts]

lemma jig_tensor (x x' : StateSpace A t ι) (y : StateSpace A t κ) (z : StateSpace A t ν) :
    reindex (jig ..) (tensor (tensor x y) (tensor x' z)) =
      tensor (tensor x' y) (tensor x z) := by
  apply address_injective
  simp only [address_reindex, address_tensor]
  have rotate {M : Type 1} [CommSemigroup M] (a b c d : M) :
      a*b*(c*d) = c*b*(a*d) := by ac_rfl
  exact rotate _ _ _ _

lemma zip_tensor (x : StateSpace A t ι) (y : StateSpace A t κ) (z : StateSpace A t ν) (w : StateSpace A t μ) :
    reindex (sumSumSumComm ..) (tensor (tensor x y) (tensor z w)) =
      tensor (tensor x z) (tensor y w) := by
  apply address_injective
  simp only [address_reindex, address_tensor]
  exact mul_mul_mul_comm _ _ _ _

lemma split_jig [GradeLaw] (w : StateSpace A t (ι ⊕ κ))
    (h : reindex (jig ..) (tensor w w) = tensor w w) :
    w = tensor w.gradeQ w.gradeK := by
  apply split_swap
  apply address_injective
  rw [address_reindex, address_power, address_power, Fintype.prod_bool, Fintype.prod_bool, mul_comm]
  have k := congrArg (address (Sum.elim (Prod.mk true) (Prod.mk false))) h
  rw [address_reindex, address_tensor, address_tensor] at k
  refine Eq.trans ?_ k
  exact congrArg₂ (· * ·)
    (congrArg (address · w) (by funext i; cases i <;> rfl))
    (congrArg (address · w) (by funext i; cases i <;> rfl))

end Exchange

open Matrix (fromBlocks)
local notation:65 g:66 " ◫ " k:66 => Matrix.fromBlocks g 0 0 k

variable {ι κ ν : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  {g : Matrix ι ι ℝ} {k : Matrix κ κ ℝ} {m : Matrix ν ν ℝ}

lemma det_join (hg : |g.det| = 1) (hk : |k.det| = 1) :
    |(g ◫ k).det| = 1 := by rw [Matrix.det_fromBlocks_zero₂₁, abs_mul, hg, hk, mul_one]

lemma mirror (hg : g.det ≠ 0) : |(g ◫ g⁻¹).det| = 1 := by
  simp [Matrix.det_fromBlocks_zero₂₁, Matrix.det_nonsing_inv, hg]

lemma turn (h : |(g ◫ k).det| = 1) : |(k ◫ g).det| = 1 := by
  rw [Matrix.det_fromBlocks_zero₂₁, mul_comm]
  simpa [Matrix.det_fromBlocks_zero₂₁] using h

lemma act_def [Digit] {A : Arena} {t : Therm} (x : StateSpace A t ι) :
    x.act g = ((x.tensor x).actUnit (g ◫ g⁻¹)).gradeQ := by
  let F : Fintype ι → DecidableEq ι → StateSpace A t ι := fun f d => @balanced _ _ _ _ f d g x
  exact congrArg₂ F (Subsingleton.elim (Fintype.ofFinite ι) inferInstance)
    (Subsingleton.elim (Classical.typeDecidableEq ι) inferInstance)

variable [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
  [CoreFacts] [CodeFacts] [PoolPass] [IdentityLaw] [TensorFacts]
  [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma escort (hg : |g.det| = 1) (e : ι ≃ κ) (h : Matrix.reindex e e g = k)
    (x : StateSpace A t ι) :
    (x.actUnit g).reindex e = (x.reindex e).actUnit k := by
  subst k
  have u : |(Matrix.reindex e e g).det| = 1 := by rw [Matrix.det_reindex_self, hg]
  have a := PrefixActions.batch_code hg
  have lim := PrefixActions.implemented hg a x
  obtain ⟨K,a⟩ := a
  obtain ⟨L,l⟩ := CodeLaw.reindex e K
  let r n := ((radial n).relabel e).toEquiv
  have b : BatchCode (Matrix.reindex e e g)
      (fun n => (r n).symm.trans ((code g n).trans (r n))) :=
    ⟨L, fun n => l hg (a n)⟩
  apply ext
  rw [val_reindex]
  refine tendsto_nhds_unique (((AmbientSpace.isometry_reindex e).continuous.tendsto _).comp lim)
    ((PrefixActions.implemented u b (x.reindex e)).congr (fun n => ?_))
  rw [Function.comp_apply, PrefixActions.shot, rho_reindex, PrefixActions.shot]
  change AmbientSpace.embed t (run (invG (r n) ⨟ (code g n ⨟ r n))
    (run (r n) (x.rho n))) = _
  erw [run_seq, run_inv, run_seq]
  exact AmbientSpace.embed_relabel ..

lemma convoy (hg : |g.det| = 1) (hk : |k.det| = 1) (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).actUnit (g ◫ k) = (x.actUnit g).tensor (y.actUnit k) := by
  have a := PrefixActions.batch_code hg
  have b := PrefixActions.batch_code hk
  have lim := (PrefixActions.implemented hg a x).prodMk_nhds (PrefixActions.implemented hk b y)
  obtain ⟨J,a⟩ := a
  obtain ⟨K,b⟩ := b
  obtain ⟨L,l⟩ := CodeLaw.prod ι κ J K
  let d n : box (ι ⊕ κ) n ≃ box ι n × box κ n := (radial (ι := ι ⊕ κ) n).divide.toEquiv
  have c : BatchCode (g ◫ k)
      (fun n => (d n).trans (((code g n).prodCongr (code k n)).trans (d n).symm)) :=
    ⟨L, fun n => l hg hk (a n) (b n)⟩
  symm
  apply ext
  rewrite [val_tensor]
  have e := (AmbientSpace.wMap_tensor.continuous.tendsto _).comp lim
  simp only [Function.uncurry_apply_pair] at e
  refine tendsto_nhds_unique e
    ((PrefixActions.implemented (det_join hg hk) c (x.tensor y)).congr (fun n => ?_))
  rw [Function.comp_apply, Function.uncurry_apply_pair, PrefixActions.shot, rho_tensor]
  change AmbientSpace.embed t (run (d n ⨟ (code g n ⨷ code k n ⨟ invG (d n)))
    (run (invG (d n)) (x.rho n ⊠ y.rho n))) = _
  rw [run_seq, run_inv', run_seq, run_par]
  exact AmbientSpace.embed_stitch (radial n) _ _

lemma jib (h : |(g ◫ k).det| = 1) (h' : |(g ◫ m).det| = 1)
    (x : StateSpace A t ι) (y : StateSpace A t κ) (z : StateSpace A t ν) :
    let w := (x.tensor y).actUnit (g ◫ k)
    let v := (x.tensor z).actUnit (g ◫ m)
    reindex (jig ..) (tensor w v) = tensor w v := by
  dsimp only
  rw [← convoy h h', escort (det_join h h') (jig ..)
    (k := (g ◫ k) ◫ (g ◫ m)) (by ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl),
    jig_tensor]

variable [GradeLaw]

lemma render (h : |(g ◫ k).det| = 1) (x : StateSpace A t ι) (y : StateSpace A t κ) :
    let w := (x.tensor y).actUnit (g ◫ k)
    w = tensor w.gradeQ w.gradeK := split_jig _ (jib h h x y y)

lemma fore (h : |(g ◫ k).det| = 1) (x : StateSpace A t ι) (y : StateSpace A t κ) :
    ((x.tensor y).actUnit (g ◫ k)).gradeQ = x.act g := by
  rw [act_def]
  have u := (PrefixActions.det_unit h).ne_zero
  rw [Matrix.det_fromBlocks_zero₂₁] at u
  have h' := mirror (left_ne_zero_of_mul u)
  have jigged := jib h h' x y x
  dsimp only at jigged
  rw [render h x y, render h' x x, jig_tensor] at jigged
  exact (inj (inj jigged).2).1

lemma full (h : |(g ◫ k).det| = 1) (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).actUnit (g ◫ k) = (x.act g).tensor (y.act k) := by
  rw [render h x y, fore h, ← fore (turn h) y x, ← tensor_comm x y, ← escort h _
    (k := k ◫ g) (by ext (i|i) (j|j) <;> rfl)]
  congr 1
  rw [render h x y, tensor_comm, gradeQ_tensor, gradeK_tensor]

lemma as_unit (hg : |g.det| = 1) (x : StateSpace A t ι) : x.act g = x.actUnit g := by
  rw [← fore (det_join hg hg) x x, convoy hg hg, gradeQ_tensor]

end Mirror

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
