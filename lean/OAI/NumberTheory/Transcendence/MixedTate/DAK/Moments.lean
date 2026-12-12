module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreBMat
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableTelescope
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Probe

/-!
# Moment coefficients in the GL telescope

Expand the composite transition on GL bar chains from stage zero to
stage r. Terms are diagonal inclusions on subsets of Rows r. If A denotes
the size of a subset, then A-integral (weighted sum) is 1, Aᵏ-integral
for fixed k>1 is eventually zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Filter Equiv

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory.Stable Modular.Segre.BMat

namespace Moments
open Rho

abbrev Subsets (r : ℕ) := Finset (Rows r)

section

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def symm {r : ℕ} (f : Subsets r → V) (s : Subsets r) : V :=
  (Fintype.card (Perm (Rows r)) : ℚ)⁻¹ • ∑ σ : Perm (Rows r), f (s.map σ.toEmbedding)

def shrink {r : ℕ} (f : Subsets (r+1) → V) (s : Subsets r) : V :=
  ca r • symm f (dblSet s) + cb r • symm f (stabSet s) + cc r • symm f ∅

def mean : {r : ℕ} → (Subsets r → V) → V
  | 0, f => f Finset.univ
  | _+1, f => mean (shrink f)

variable {r : ℕ}

lemma mean_map (f : Subsets r → V) (φ : V →+ W) :
    φ (mean f) = mean (fun s => φ (f s)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [mean, ih]
    refine congrArg mean (funext fun s => ?_)
    simp only [shrink, symm, map_add, map_rat_smul, map_sum]

lemma mean_smul (a : ℚ) (f : Subsets r → V) :
    mean (fun s => a • f s) = a • mean f :=
  (mean_map f (a • AddMonoidHom.id _)).symm

def weight (r : ℕ) : Subsets r → ℚ :=
  mean (r := r) (fun s t => if s = t then 1 else 0)

lemma mean_weight (f : Subsets r → V) :
    mean f = ∑ s, weight r s • f s := by
  let φ : (Subsets r → ℚ) →+ V :=
    { toFun := fun v => ∑ s, v s • f s
      map_zero' := by simp
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib] }
  change _ = φ (weight r)
  rw [weight, mean_map]
  congr; funext; simp [φ, ite_smul]

end

def moment (r k : ℕ) : ℚ :=
  mean (r := r) (fun s => (s.card : ℚ) ^ k)

lemma moment_eq (r k : ℕ) :
    moment r k = ∑ s, weight r s * (s.card : ℚ) ^ k :=
  mean_weight _

lemma moment_step (r : ℕ) {k : ℕ} (hk : 0 < k) :
    moment (r+1) k = (ca r * 2^k + cb r) * moment r k := by
  unfold moment
  rw [mean, ← smul_eq_mul, ← mean_smul]
  refine congrArg mean (funext fun s => ?_)
  simp only [shrink, symm, Finset.card_map, Blocks.normalized_sum_const,
    card_dblSet, card_stabSet, Finset.card_empty, Nat.cast_zero,
    zero_pow hk.ne', Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  simp only [smul_eq_mul]
  ring

lemma moment_one (r : ℕ) : moment r 1 = 1 := by
  induction r with
  | zero => simp [moment, mean, size]
  | succ r ih => rw [moment_step r (by decide), pow_one, ca_add_cb, ih, one_mul]

lemma moment_zero {k : ℕ} (hk : 2 ≤ k) : ∀ᶠ r in atTop, moment r k = 0 := by
  obtain ⟨r,_,h⟩ := schedule_cofinal hk 0
  filter_upwards [eventually_ge_atTop (r+1)] with s hs
  induction hs with
  | refl => rw [moment_step r (by omega), cb, h, add_neg_cancel, zero_mul]
  | step _ ih => rw [moment_step _ (by omega), ih, mul_zero]

lemma moment_all (n : ℕ) :
    ∀ᶠ r in atTop, ∀ k ∈ Finset.Icc 2 n, moment r k = 0 :=
  (eventually_all_finset _).mpr (fun _ h => moment_zero (Finset.mem_Icc.mp h).1)

/-! ## GL expansion -/

def map {r s : ℕ} (f : Rho (Rows r) (Rows s)) : GLChains.{0} r ⟶ GLChains s where
  app R := chainsMap (f.app R)
  naturality _ _ i := chainsMap_comm (fun x => (f.naturality i.hom x).symm)

lemma map_comp {r s t : ℕ} (f : Rho (Rows r) (Rows s)) (g : Rho (Rows s) (Rows t)) :
    map (g.comp f) = map f ≫ map g :=
  NatTrans.ext (funext fun _ => chainsMap_comp (g.app _) (f.app _))

abbrev includeDiag {r : ℕ} (S : Subsets r) : GLChains.{0} 0 ⟶ GLChains r :=
  map (diag S)

lemma diag_after {r s : ℕ} (S : Subsets r) (T : Subsets s) (f : Rho (Rows r) (Rows s))
    (h : f.comp (diag S) = diag T) :
    includeDiag S ≫ map f = includeDiag T := by
  erw [includeDiag, ← map_comp]
  exact congrArg (map (r := 0)) h

lemma symm_diag {r : ℕ} (S : Subsets r) :
    includeDiag S ≫ glAvg r = symm includeDiag S := by
  have h (σ : Perm (Rows r)) :
      includeDiag S ≫ glPerm σ = includeDiag (S.map σ.toEmbedding) :=
    diag_after _ _ (perm σ) (perm_diag σ S)
  rw [glAvg_eq, Cx.comp_smul_nat, Preadditive.comp_sum]
  simp only [h]; rfl

lemma shrink_diag {r : ℕ} (S : Subsets r) :
    includeDiag S ≫ glStep r = shrink includeDiag S := by
  have d : includeDiag S ≫ glDbl r = includeDiag (dblSet S) :=
    diag_after _ _ (dbl r) (dbl_diag S)
  have s : includeDiag S ≫ glStab r = includeDiag (stabSet S) :=
    diag_after _ _ (stab r) (stab_diag S)
  have z : includeDiag S ≫ glTrivial r = includeDiag ∅ :=
    diag_after _ _ (zero _ _) (zero_diag S)
  rw [glStep_eq, ← Category.assoc]
  simp only [Preadditive.comp_add, Cx.comp_smul_nat, d, s, z, Preadditive.add_comp,
    Cx.rat_smul_comp_nat, symm_diag]
  rfl

lemma expansion (r : ℕ) :
    Probe.steps glStep (Nat.zero_le r) = ∑ s, weight r s • includeDiag s := by
  rw [← mean_weight]
  induction r with
  | zero =>
    rw [Probe.steps_refl, mean, includeDiag]
    have e : diag (Finset.univ : Subsets 0) = Rho.id _ := diag_univ_one
    rw [e]
    exact NatTrans.ext (funext fun _ => chainsMap_id.symm)
  | succ r ih =>
    rw [Probe.steps_succ _ (Nat.zero_le r), ih]
    simp only [mean]
    change Preadditive.rightComp _ (glStep r) (mean includeDiag) = _
    rw [mean_map]
    exact congrArg mean (funext fun s => shrink_diag s)

/-- Given the surjectivity hypothesis about the GL telescope,
at sufficiently large stages we can represent the weighted diagonal
expansion of an element at stage zero by an ordinary bar class. -/
lemma eventually_lift (F : Probe CommRingCat.{0}) (R : CommRingCat.{0}) (i j : ℤ)
    (eval : ∀ P : CommRingCat ⥤ Cx, (P.obj R).H j → F.H P i)
    (nat : ∀ {P Q} (f : P ⟶ Q) x, eval _ ((f.app R).H j x) = F.map f i (eval _ x))
    (surj : Function.Surjective (eval TelGL)) (z : F.H (GLChains 0) i) :
    ∀ᶠ r in atTop, ∃ x, eval (GLChains r) x =
      ∑ s, weight r s • F.map (includeDiag s) i z := by
  have T := F.tel glStep i
  obtain ⟨y, hy⟩ := surj (F.map (intoTelGL 0) i z)
  obtain ⟨n, x, hx⟩ := Cx.tel.H_surj (fun r => (glStep r).app R) y
  change ((intoTelGL n).app R).H j x = y at hx
  obtain ⟨m,h,e⟩ := T.eq ((((nat _ x).symm.trans (congrArg _ hx)).trans hy).trans
    (T.comm (Nat.zero_le _) z).symm)
  filter_upwards [eventually_ge_atTop m] with r g
  use ((Probe.steps glStep (h.trans g)).app R).H j x
  rw [nat, T.step_trans h g, e, ← T.step_trans h g, ← T.step_trans (Nat.zero_le _) _]
  dsimp only
  rw [expansion, F.map_sum_hom, AddMonoidHom.finsetSum_apply]
  simp only [Probe.map_smul_hom, AddMonoidHom.smul_apply]

end Moments
end OAI.NumberTheory.Transcendence.MixedTate.DAK
