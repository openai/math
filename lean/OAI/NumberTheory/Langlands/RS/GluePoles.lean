module

public import OAI.NumberTheory.Langlands.UCusp.SatakeLaws
public import OAI.NumberTheory.Langlands.RS.PairAPI
public import OAI.NumberTheory.Langlands.RS.RSTemperedPoles
public import OAI.NumberTheory.Langlands.StrongAPI
public import OAI.NumberTheory.Langlands.RS.RSFinitePoles
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalChar.LocalLBasic
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.EulerData.HasContinuation.RightOrder
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.UCusp.Operations
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.ProductFormula

/-!
# Pole law from finite-part order information and functional equation
-/

public section

namespace OAI.NumberTheory.Langlands.RS

open Analysis.Langlands Langlands Langlands.Extensions

open Complex Classical
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
  {π : UCusp F n} {τ : UCusp F m}

set_option backward.isDefEq.respectTransparency.types false in
lemma Exceptional.unique [NeZero m] {b c} (h : Exceptional π τ b)
    (h' : Exceptional π τ c) : b = c := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨_, h⟩ := h'
  change τ.dual.shift b = τ.dual.shift c at h
  have he := congrArg (fun x => x.central.param) h
  have param (z : ℂ) : (HeckeChar.normPow F z).param = z := by
    apply cpowHom_injective
    rw [HeckeChar.cpowHom_param]
    exact ContinuousMonoidHom.ext fun x => by simp [HeckeChar.normPow]
  simpa [UCusp.shift, UCusp.param_central_twist, NeZero.ne, param] using he

lemma PoleLaw.glue [NeZero m]
    (hc : CompletionLaw π τ) (ht : (π.pair τ).Tempered)
    (h : ∀ s : ℂ, 0 < s.re →
      if s.re = 1 ∧ Exceptional π τ (-s.im)
      then (π.pair τ).L.ord s = -1
      else 0 ≤ (π.pair τ).L.ord s) :
    PoleLaw π τ := by
  let Q (s : ℂ) : Prop := (s.re = 0 ∨ s.re = 1) ∧ Exceptional π τ (-s.im)
  have all (s : ℂ) :
      if Q s then (π.pair τ).completed.ord s = -1 else 0 ≤ (π.pair τ).completed.ord s := by
    wlog hs : 0 < s.re generalizing s
    · rw [hc.fe.ord]
      have q : Q (1-conj s) ↔ Q s := by simp [Q, sub_eq_zero, @eq_comm ℝ 1, or_comm]
      simpa only [q] using this (1-conj s) (by simp; linarith)
    rw [ht.ord_completed hs]
    simpa [Q, hs.ne'] using h s hs
  constructor
  · intro hn s
    simpa [Q, not_exists.mp hn] using all s
  · intro c he s
    have q : Q s ↔ s = -(I * c) ∨ s = 1 - I * c := by
      have : Exceptional π τ (-s.im) ↔ -s.im = c :=
        ⟨fun h' => h'.unique he, fun h' => h'.symm ▸ he⟩
      simp [Q, Complex.ext_iff, this, neg_eq_iff_eq_neg, or_and_right]
    simpa [q] using all s


variable [NeZero n] [NeZero m] [FiniteUpper F] [FiniteLower F]

open Filter

/-- Recover the two possible orders from real-axis results.
Only unramified twisting is needed. -/
lemma from_finite (hc : CompletionLaw π τ) (hp : π.loc.Tempered)
    (ht : (π.pair τ).Tempered)
    (hd : (π.pair π.dual).Tempered)
    (htw : ∀ c : ℝ, ∀ᶠ v in cofinite,
      (π.pair (τ.shift c)).roots v = ((π.pair τ).translate (I*c)).roots v) :
    PoleLaw π τ := by
  apply PoleLaw.glue hc ht
  intro s hs
  have ht' : 0 < (s.re : ℂ).re := hs
  have q := hc.continuation.translate (I*s.im)
  have growth : ((π.pair τ).translate (I*s.im)).HasGrowth 0 := by
    simpa using ht.growth.translate (I*s.im)
  rw [show (π.pair τ).L.ord s = ((π.pair τ).translate (I*s.im)).L.ord s.re by
    rw [hc.continuation.L_translate, MerUnits.ord_translate, mul_comm I, re_add_im]]
  have f := FiniteUpper.law π (τ.shift s.im)
  have lower := (f.bound _ hs).trans
    (f.continuation.ord_le_of_cofinite q growth ht' (htw s.im))
  rw [UCusp.dual_shift] at lower
  unfold Exceptional
  split_ifs at lower ⊢ with he
  · refine le_antisymm ?_ lower
    obtain ⟨hre,rfl,he⟩ := he
    have eq : π.dual = τ.shift s.im := by
      change π = τ.dual.shift (-s.im) at he
      rw [he, UCusp.dual_shift, UCusp.dual_dual, neg_neg]
    refine (q.ord_le_of_cofinite (FiniteUpper.law π π.dual).continuation hd.growth ht'
      (by rw [eq]; exact (htw _).mono fun _ => Eq.symm)).trans ?_
    rw [hre, ofReal_one]
    have := FiniteLower.pole π hp
    omega
  · exact lower

variable (F)

theorem temperedPoles [StrongFE F] [PairTheory F] [Satake.Law] [HasFlath] :
    TemperedPoles F where
  poles π τ hp ht := by
    have temp {n m : ℕ} [NeZero n] [NeZero m] {p : UCusp F n} {t : UCusp F m}
        (h : p.loc.Tempered) (h' : t.loc.Tempered) : (p.pair t).Tempered :=
      (PairTheory.law _ _ h h' p.eventually_spherical t.eventually_spherical).tempered
    apply from_finite (StrongFE.law _ _ hp ht) hp (temp hp ht)
    · refine temp hp fun v => ?_
      rw [π.loc_dual]
      exact PairTheory.tempered_dual _ hp v
    intro c
    have u : (HeckeChar.normPow F (I*c)).IsUnitary :=
      fun x => by rw [HeckeChar.norm_normPow]; simp
    filter_upwards [π.eventually_spherical, τ.eventually_spherical,
      (τ.shift c).eventually_spherical, τ.eventually_satake_twist _ u]
      with v h1 h2 h3 hv
    have mu :
        (((HeckeChar.normPow F (I*c)).localComponent v (uniformizer _) : ℂ)) =
        (v.q : ℂ) ^ (-(I*c)) := by
      rw [← v.resCard_comp, ← LocalChar.normPow_uniformizer, LocalChar.coe_normPow,
        HeckeChar.localComponent_apply, HeckeChar.coe_normPow, IdeleClass.modulus_single]
      rfl
    rw [(FiniteUpper.law _ _).roots _ h1 h3, EulerData.roots_translate,
      (FiniteUpper.law _ _).roots _ h1 h2, UCusp.shift, hv, mu,
      Multiset.tensor_comm, Multiset.map_mul_tensor, Multiset.tensor_comm]

end OAI.NumberTheory.Langlands.RS
