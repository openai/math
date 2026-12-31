module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid.Statement
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Statements
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Last
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Constant
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid.Models
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid.Descent
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid.Extract
import OAI.NumberTheory.Langlands.HasseProof
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Deducing the capsule from Hasse and zeta
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid
open _root_.NumberField AlgebraicGeometry.Langlands.EtaleTheory _root_.CategoryTheory

open Hasse Constant

variable {F : Type} [Field F] [NumberField F]

private theorem good {X : Var F} {v : FinPlace F} {Y} (m : Model X v Y) :
    ∃ M : (coeff X).GoodModel inc v, M.data = (coeff (Y.change (complete v))).map inc := by
  obtain ⟨i, f, h⟩ := m
  let b : Y.BaseOver _ X := ⟨f, h⟩
  let T := Y.change (complete v)
  obtain ⟨c, -⟩ := b.factor
    ((Y.changeOver (complete v)).trans (T.changeOver (algebraMap _ v.Comp)))
    (complete_square v i).symm
  exact good_local X v _ c

variable [Cohomology] [FiniteDimensionality] [HodgeTrace]
  [PeriodRings] [LocalWDData]
  {X : Var F} {d : ℕ}
  {p : ℕ} [Fact p.Prime]

structure Input (X : Var F) (d : ℕ) : Prop where
  hw (m) {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) :
    (coeff X).system.FullClaim inc m ι
  z {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) :
    (coeff X).ZetaClaim inc d ι ∧ (coeff X).Final inc d ι

private theorem counts [Var.Spread] [LocalWDTheory]
    (h : Input X d) (ι : QpBar p ≃+* ℂ) :
    Counts X d (fun m => ((coeff X).system.data inc m ι).roots) where
  cofinite := models X
  fields := fields
  norm v Y model m _ := by
    obtain ⟨M, -⟩ := good model
    obtain ⟨l, hl, hp⟩ := Nat.exists_infinite_primes (v.p.val+1)
    have : Fact l.Prime := ⟨hp⟩
    obtain ⟨κ⟩ := exists_padic_complex_equiv l
    have away : v.p.val ≠ l := by omega
    have G := (h.hw m κ).realization.geometric
    have a : ((coeff X).system.rep inc m κ).Good v :=
      ⟨away, (h.z κ).1.unramified m M away⟩
    rw [((h.hw m ι).compatible κ).data, System.data, FRep.pureData_roots,
      (G.wd_unramified a).eulerRoots, G.wd_roots_frob_inv a]
    intro α hα
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hα
    exact (h.z κ).2.norm m M away z hz
  trace v Y model n hn K _ _ card j := by
    obtain ⟨f, rfl⟩ := via_residue v j
    obtain ⟨M, r⟩ := good model
    let T := Y.change (complete v)
    have product := formal_local X v T M r ((h.z ι).1.good M)
    have counted := extract _ _ _ (fun i => System.poly_roots _ inc i ι v) product hn
    have bn : Nat.card K = Nat.card (resField v.Comp) ^ n := by
      rw [card, ← v.resCard_comp]
      rfl
    let b : Y.BaseOver (reduce v) _ :=
      (Y.changeOver (complete v)).trans (T.changeOver (IsLocalRing.residue _))
    obtain ⟨e⟩ := points_equiv (Ω := resField (AlgClosure v.Comp)) b f bn
    have := counted.1
    exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e]; exact counted.2⟩

open MerUnits

private theorem analytic (h : Input X d) (ι : QpBar p ≃+* ℂ) {m : ℕ} (hm : m ≤ 2*d) :
    let L := (coeff X).system
    let D := L.data inc m ι
    Analytic m d D.roots D.L (D.Lambda m) (L.completion inc (2*d-m) ι) := by
  intro L D
  let V := L.rep inc m ι
  have law : D.PureLaw m (V.tateRank m) := (h.hw m ι).toPureLaw
  have arch μ (hμ : μ ∈ D.shifts) : μ.im = 0 ∧ -(m : ℝ) / 2 ≤ μ.re := by
    simpa using law.arch μ hμ
  have unit (s : ℂ) (hs : (m : ℝ) / 2 < s.re) :
      (D.Lambda m).ord s = D.L.ord s := by
    have e := ord_ofShifts_eq_zero (A := D.shifts) (s := s)
      (fun μ hμ => by linarith [(arch μ hμ).2])
    simp [EulerData.Lambda, EulerData.conductorFactor, EulerData.archFactor, e]
  have even (h : -(V.tateRank m : ℤ) < 0) : Even m := by
    unfold FRep.tateRank at h
    split at h
    · rename_i e
      exact_mod_cast e
    · simp at h
  constructor
  · simpa using law.growth.norm_le
  · intro s hs
    obtain ⟨o, a, b⟩ := (h.hw m ι).product s (by linarith)
    have nz := (ord_eq_zero_iff D.L s).mp o
    rw [show factor D.roots s = L.localValue inc m ι s by
      rw [System.localValue_eq]
      exact funext fun v => (ofRoots_apply v.one_lt_q _ s).symm]
    exact ⟨a, b, Mer.analyticAt_of_ne_zero nz, nz⟩
  · exact meromorphic _
  · intro s hs
    have hs' : D.L.ord s < 0 := by simpa using hs
    obtain rfl := law.poles_L hs'
    exact ⟨by simp, even (law.right_L ▸ hs')⟩
  · intro s hs hz
    simpa using law.zeros (s := s) (by rw [unit s hs]; simpa using hz)
  · refine ⟨_, D.conductor_pos, D.shifts, arch, fun z => ?_⟩
    let C := D.conductorFactor.translate (-((((m : ℤ) : ℂ) + 1) / 2))
    filter_upwards [eventuallyEq_mul (C * D.archFactor) D.L z, eventuallyEq_mul C D.archFactor z]
      with s a b
    refine a.trans ?_
    rw [b, EulerData.archFactor, ofShifts_apply, translate_apply,
      EulerData.conductorFactor, expLinear_apply,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr D.conductor_pos.ne'),
      Complex.ofReal_log D.conductor_pos.le]
    push_cast
    ring_nf
  · exact meromorphic _
  · have sd := selfDual X
    obtain ⟨ε, -, eq, sign⟩ := (h.hw m ι).fe
    refine ⟨ε, ?_, fun s => ?_⟩
    · rcases sign sd with rfl|rfl <;> simp
    have a := congrArg (fun f : MerUnits => f s) eq
    rw [(h.z ι).2.cross (show m + (2*d-m) = 2*d by omega)] at eq
    have b := congrArg (fun f : MerUnits => f s) eq
    rw [const_mul_apply, reflect_apply, ← (h.hw _ ι).selfDual sd] at a b
    exact ⟨a, b⟩
  · intro s hs
    have hs' : (D.Lambda m).ord s < 0 := by simpa using hs
    have p := law.poles hs'
    refine ⟨by simpa using p, even ?_⟩
    rcases p with rfl|rfl
    · exact law.left ▸ hs'
    · exact law.right ▸ hs'
  · intro s hs
    simpa using law.zeros (s := s) (by simpa using hs)

theorem capsule [Var.Spread] [LocalWDTheory]
    (h : ∀ (F : Type) [Field F] [NumberField F] (X : Var F) (d : ℕ),
      AG.PureDim X.obj.left d → Input X d) : Statement := by
  intro F _ _ X d hd
  obtain ⟨ι⟩ := exists_padic_complex_equiv 2
  exact ⟨_, counts (h F X d hd) ι,
    fun m => (coeff X).system.completion inc m ι,
    fun m hm => ⟨_, analytic (h F X d hd) ι hm⟩⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid
