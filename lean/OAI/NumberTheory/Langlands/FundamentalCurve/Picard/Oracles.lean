module

public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.Cosparse
public import OAI.NumberTheory.Langlands.PicardTrace
public import OAI.NumberTheory.Langlands.PicardLoc
public import OAI.NumberTheory.Langlands.HeckeUnitary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Ramification

import OAI.NumberTheory.Langlands.PrimeSummable

/-!
# Recurrence and split contracts

Intermediate goals for Picard realization. Also cosparse accuracy lemmas.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open GlobalLanglandsGroup Set _root_.Filter
open scoped ContDiff

section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [StabProjection K]
variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

/-- Exact agreement for positive first prime slices except on sparse p. -/
def Samples
    (η : IdeleClass F →ₜ* Circle) (l : ZF K ι →ₜ* Circle) : Prop :=
  ∀ᶠ p : Nat.Primes in cosparse, ∀ v : FinPlace F, v.p = p → v.q = p →
    ∀ Q : Prolong K ι v, ∀ z : Q.D, (Q.time z).toAdd = logPrime p →
      l z.val = η (Q.locClass z)

lemma above_eventually {F : Type} [Field F] [NumberField F]
    {r : FinPlace F → Prop} (h : ∀ᶠ v in cofinite, r v) :
    ∀ᶠ p in cosparse, ∀ v : FinPlace F, v.p = p → r v := by
  have he := ((eventually_cofinite.mp h).image FinPlace.p).compl_mem_cofinite
  apply Eventually.mono (cosparse_le_cofinite he)
  rintro p hp v rfl
  exact of_not_not fun hv => hp ⟨v,hv,rfl⟩

lemma samples_of_cofinite {η : IdeleClass F →ₜ* Circle} {l : ZF K ι →ₜ* Circle}
    (h : ∀ᶠ v : FinPlace F in cofinite, ∀ Q : Prolong K ι v, ∀ z : Q.D, l z.val = η (Q.locClass z)) :
    Samples η l := by
  filter_upwards [above_eventually h] with p hp v hvp _ Q z _ using hp v hvp Q z

variable (K)

/-- Sensor output suffices for a cosparse criterion. -/
def SplitOracle : Prop :=
  ∀ (F : GField) (η : IdeleClass F →ₜ* Circle), (∀ v, Unram K F.base η v) →
    ∃ l : ZF K F.base →ₜ* Circle, Samples η l

variable [MeasurableSpace K] [Wave K]

def RecOracle : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (η : IdeleClass F →ₜ* Circle) (l : ZF K ι →ₜ* Circle), Samples η l → PicardRealizes η l ∧
    ∀ {h : ℝ → ℂ}, ContDiff ℝ ∞ h → HasCompactSupport h →
      Wave.Lsub (KF K ι) (fun z => h z.1.toAdd * (l z : ℂ)) =
        (HeckeChar.euler (PontryaginDual.toUnits η)).trace h

variable {K}

lemma realize_all [WeilLocalization] [GlobalWeilLaws] [PrimeDistribution K]
    (rs : RecOracle K) (sp : SplitOracle K)
    [IsGalois ℚ F] (η : IdeleClass F →ₜ* Circle)
    (hc : ∀ᶠ v in cofinite, Unram K ι η v) :
    ∃ f : ZF K ι →ₜ* Circle, PicardRealizes η f := by
  have h : RealizesUnram K := by
    intro E θ u
    obtain ⟨l,hl⟩ := sp E θ u
    exact ⟨l,(rs E E.base θ l hl).1⟩
  obtain ⟨f,hf⟩ := partial_of_unram K ι η h hc
  exact ⟨f,(rs F ι η f (samples_of_cofinite hf)).1⟩

lemma trace_all [HasPicard K] [PicardLoc K] (rs : RecOracle K) :
    PicardTrace K := by
  constructor
  intro F _ _ ι χ hχ f hs hc
  let η : IdeleClass F →ₜ* Circle := hχ.toDual
  have agree := (PicardLoc.isPicardMap (K := K) ι).comp η
  have samp := samples_of_cofinite (Eventually.of_forall
    (fun v Q z => agree (v := v) Q z))
  have ht := (rs _ ι η _ samp).2 hs hc
  rw [show PontryaginDual.toUnits η = χ from PontryaginDual.toDual_toUnits hχ] at ht
  exact ht

end

open Real

/-- Bounded shell counts imply cosparse (cf. first exit). -/
lemma sparse_of_shell {s : Set Nat.Primes} (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (j : ℕ) (u : Finset Nat.Primes), (∀ p ∈ u, p ∈ s ∧ j ≤ logPrime p ∧
      logPrime p < j + 1) → u.card ≤ C) :
    IsSparse s := by
  intro n
  obtain ⟨A,hA,bound⟩ := polynomial_exp_bound n
    (show (-1/2 : ℝ) < -1/4 by norm_num)
  have sm : Summable (fun j : ℕ => C * (A * exp (-1/4 * j))) := by
    simp_rw [mul_comm (-1/4 : ℝ), Real.exp_nat_mul]
    exact ((summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (by norm_num))).mul_left A).mul_left C
  apply summable_of_sum_le (c := ∑' j : ℕ, C * (A * exp (-1/4 * j)))
  · intro p
    have := logPrime_pos p
    change 0 ≤ exp _ * _
    positivity
  classical
  intro v
  let k : s → ℕ := fun p => ⌊logPrime p⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := k) (t := v.image k) (fun i hi => Finset.mem_image_of_mem k hi)]
  refine le_trans ?_ (sm.sum_le_tsum (v.image k) (by intros; positivity))
  apply Finset.sum_le_sum
  intro j _
  let w := v.filter fun p => k p = j
  have hw (p : s) (hp : p ∈ w) : j ≤ logPrime p ∧ logPrime p < j + 1 := by
    rw [← (Finset.mem_filter.mp hp).2]
    exact ⟨Nat.floor_le (logPrime_pos p).le, Nat.lt_floor_add_one _⟩
  have wc : w.card ≤ C := by
    rw [← Finset.card_image_of_injective w Subtype.val_injective]
    apply h j
    intro p hp
    obtain ⟨p,hpw,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨p.2, hw p hpw⟩
  apply le_trans (Finset.sum_le_sum (g := fun _ => A * exp (-1/4 * j)) ?_)
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right wc (by positivity)
  intro p hp
  rw [mul_comm, show -logPrime p.val / 2 = -1/2 * logPrime p.val by ring]
  apply (bound _ (logPrime_pos _).le).trans
  apply mul_le_mul_of_nonneg_left _ hA.le
  exact exp_le_exp.mpr (by linarith [(hw p hp).1])

lemma cosparse_of_shell {P : Nat.Primes → Prop} (C : ℝ)
    (h : ∀ᶠ j : ℕ in atTop, ∀ u : Finset Nat.Primes, (∀ p ∈ u, ¬ P p ∧ j ≤ logPrime p ∧
      logPrime p < j + 1) → u.card ≤ C) :
    ∀ᶠ p in cosparse, P p := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  have ge : ∀ᶠ p in cosparse, (b:ℝ) ≤ logPrime p := by
    have ti : Tendsto (fun p => primeTime (p,1)) cosparse atTop :=
      tendsto_primeTime.comp (((show Function.Injective (fun p : Nat.Primes => (p,(1:ℕ+)))
        from fun _ _ e => congrArg Prod.fst e).tendsto_cofinite).mono_left cosparse_le_cofinite)
    simpa using ti.eventually (eventually_ge_atTop (b:ℝ))
  suffices he : ∀ᶠ p in cosparse, (b:ℝ) ≤ logPrime p → P p from ge.mp he
  apply mem_cosparse.mpr
  apply sparse_of_shell (max C 0) (le_max_right ..)
  intro j u hu
  simp only [mem_compl_iff,mem_ofPred_eq,Classical.not_imp] at hu
  rcases u.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · simp
  obtain ⟨⟨hbp,_⟩,_,hpj⟩ := hu p hp
  apply le_trans _ (le_max_left ..)
  apply hb j
  · have : (b:ℝ) < j + 1 := hbp.trans_lt hpj
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  · intro p hp
    exact ⟨(hu p hp).1.2, (hu p hp).2⟩

open scoped _root_.Topology

/-- To rule out any nontrivial discrepancy eventually, test its powers.
In application, `d p x` means the split-prime discrepancy `x` occurs
at the rational prime `p`, and eventual means cosparse. -/
theorem eventually_nss {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
    {ι : Type*} {l : Filter ι} (d : ι → G → Prop)
    (h : ∀ y : G, y ≠ 1 → ∃ V ∈ 𝓝 y,
      ∀ᶠ p in l, ∀ x, d p x → ∀ n : ℕ, x ^ n ∉ V) :
    ∀ᶠ p in l, ∀ x, d p x → x = 1 := by
  obtain ⟨U,u,nss⟩ := IsLie.nss_zpow G
  have i : ContinuousAt (fun x : G => x⁻¹) 1 := continuous_inv.continuousAt
  obtain ⟨V,s,op,v⟩ := mem_nhds_iff.mp (inter_mem u (i.preimage_mem_nhds
    (show U ∈ 𝓝 ((1 : G)⁻¹) by simpa using u)))
  have hit : ∀ᶠ p in l, ∀ x, d p x → ∀ n : ℕ, x ^ n ∉ Vᶜ := by
    apply op.isClosed_compl.isCompact.induction_on
      (p := fun W => ∀ᶠ p in l, ∀ x, d p x → ∀ n : ℕ, x ^ n ∉ W)
    · simp
    · intro a b sub hb
      exact hb.mono fun _ h' x hx n bad => h' x hx n (sub bad)
    · intro a b ha hb
      filter_upwards [ha,hb] with p hp k x hx n
      exact fun bad => bad.elim (hp x hx n) (k x hx n)
    · intro y hy
      obtain ⟨W,w,k⟩ := h y (fun e => hy (e.symm ▸ v))
      exact ⟨_, mem_nhdsWithin_of_mem_nhds w, k⟩
  simp only [mem_compl_iff,not_not] at hit
  filter_upwards [hit] with p hp x hx
  apply nss
  rintro (n|n)
  · simpa using (s (hp x hx n)).1
  · simpa using (s (hp x hx (n+1))).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
