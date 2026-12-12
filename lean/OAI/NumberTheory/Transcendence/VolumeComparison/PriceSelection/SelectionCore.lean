module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Probability
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Selection core

Weak limit of bit laws with good marginals (related: *p-adic Schanuel*,
proof of Lemma 8.4). We use this *unconditionally*, without
keeping angles fixed. The limsup event still has positive
probability. Inside it find a compact K of positive mass. Every
finite shadow of K, i.e. only requiring membership after
restriction to a finite prefix, thus has high probability (bounded
below uniformly) in the weak limit, hence similarly for the
approximating laws (eventually, depending on the prefix length).

Also a little compactness lemma `consolidate` to pass from
realizing arbitrarily large prefixes from K (frequently) to one
string in K all of whose prefixes can be realized frequently.
Now also covers the limiting-law calculations from BoardwalkProof
(which adapted the calculations here).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open MeasureTheory ProbabilityTheory Filter Topology

namespace Lockwork

lemma hp_all {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    {P : ℕ → Θ → Prop} {δ : ℝ} (hp : ∀ n, HP μ δ (P n))
    (step : ∀ m n, m ≤ n → ∀ θ, P n θ → P m θ) :
    HP μ δ (fun θ => ∀ n, P n θ) := by
  have mono : Monotone fun n => {θ | ¬ P n θ} :=
    fun m n mn θ => mt (step m n mn θ)
  rw [HP, show {θ | ¬ ∀ n, P n θ} = ⋃ n, {θ | ¬ P n θ} from Set.ext fun _ => by simp]
  exact le_of_tendsto
    ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop mono))
    (.of_forall hp)

abbrev Bits := ℕ → Bool

/-- Prefix through j inclusive. -/
def pre (j : ℕ) (x : Bits) : Fin (j + 1) → Bool := fun i => x i

lemma pre_eq {j : ℕ} {x y : Bits} :
    pre j x = pre j y ↔ ∀ i ≤ j, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i, Nat.lt_succ_of_le hi⟩,
   fun h => funext fun i => h i (Nat.le_of_lt_succ i.isLt)⟩

lemma pre_of_le {i j : ℕ} {x y : Bits} (ij : i ≤ j) (h : pre j x = pre j y) :
    pre i x = pre i y :=
  pre_eq.mpr fun k ki => pre_eq.mp h k (ki.trans ij)

private lemma clopen (j : ℕ) (R : (Fin (j + 1) → Bool) → Prop) :
    IsClopen {x | R (pre j x)} :=
  (isClopen_discrete {s | R s}).preimage (f := pre j)
    (continuous_pi fun i => continuous_apply i.val)

/-- Consolidate prefix witnesses. -/
lemma consolidate {S : ℕ → Type*} {l : Filter ℕ} {K : Set Bits} (hK : IsCompact K)
    (X : ∀ b, S b → Bits) (G : ∀ b, S b → Prop)
    (h : ∀ n, ∃ᶠ b in l, ∃ a, G b a ∧ ∃ x ∈ K, pre n (X b a) = pre n x) :
    ∃ x ∈ K, ∀ n, ∃ᶠ b in l, ∃ a, G b a ∧ pre n (X b a) = pre n x := by
  let R (n : ℕ) s b := ∃ a, G b a ∧ pre n (X b a) = s
  -- Candidate strings whose n-prefix can be realized frequently.
  let C n := K ∩ {x | ∃ᶠ b in l, R n (pre n x) b}
  have nested n : C (n + 1) ⊆ C n := by
    rintro x ⟨hx, hn⟩
    refine ⟨hx, Frequently.mono hn ?_⟩
    rintro b ⟨a, ha, hx⟩
    exact ⟨a, ha, pre_of_le (Nat.le_succ n) hx⟩
  have closed n : IsClosed (C n) :=
    hK.isClosed.inter (clopen n (fun s => ∃ᶠ b in l, R n s b)).isClosed
  have ne n : (C n).Nonempty := by
    have f : ∃ᶠ b in l, ∃ s, s ∈ pre n '' K ∧ R n s b :=
      (h n).mono fun b ⟨a, ha, x, hx, hx'⟩ => ⟨_, ⟨x, hx, rfl⟩, a, ha, hx'⟩
    obtain ⟨s, hs⟩ := frequently_exists.mp f
    obtain ⟨-, ⟨x, hx, rfl⟩, -⟩ := hs.exists
    exact ⟨x, hx, hs.mono fun _ => And.right⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    nested ne (closed 0).isCompact closed
  exact ⟨x, (Set.mem_iInter.mp hx 0).1, fun n => (Set.mem_iInter.mp hx n).2⟩

/-- Record law and ultralimit. -/
structure Charts {S : ℕ → Type*} [∀ b, MeasurableSpace (S b)]
    (μ : ∀ b, Measure (S b)) (X : ∀ b, S b → Bits) (U : Ultrafilter ℕ) where
  law : ℕ → ProbabilityMeasure Bits
  lim : ProbabilityMeasure Bits
  spec (b) : (law b).toMeasure = (μ b).map (X b)
  weak : Tendsto law U (𝓝 lim)
  rh : ∀ b, AEMeasurable (X b) (μ b)

section

variable {S : ℕ → Type*} [∀ b, MeasurableSpace (S b)]
    {μ : ∀ b, Measure (S b)} {X : ∀ b, S b → Bits} {U : Ultrafilter ℕ}
    (c : Charts μ X U)

/-- Such charts exist by compactness. -/
lemma charted [∀ b, IsProbabilityMeasure (μ b)]
    (hx : ∀ b, AEMeasurable (X b) (μ b)) : Nonempty (Charts μ X U) := by
  let ν (b : ℕ) : ProbabilityMeasure Bits := ⟨_, (Measure.isProbabilityMeasure_map_iff (hx b)).2 inferInstance⟩
  exact ⟨ν, _, fun _ => rfl, (U.map ν).le_nhds_lim, hx⟩

lemma Charts.cl (A) (hA : IsClopen A) :
    Tendsto (fun b => (c.law b).toMeasure.real A) U (𝓝 (c.lim.toMeasure.real A)) :=
  NNReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto c.weak hA)

lemma Charts.ev (A) (hA : IsClopen A) :
    Tendsto (fun b => (μ b).real (X b ⁻¹' A)) U (𝓝 (c.lim.toMeasure.real A)) := by
  refine (c.cl _ hA).congr fun b => ?_
  rw [c.spec]
  exact congrArg ENNReal.toReal
    (Measure.map_apply_of_aemeasurable (c.rh b) hA.isClosed.measurableSet)

lemma Charts.marginal {δ : ℝ}
    (h : ∀ j, ∀ᶠ b in U, HP (μ b) δ (fun a => X b a j = true))
    (j : ℕ) : HP c.lim.toMeasure δ (fun x => x j = true) :=
  le_of_tendsto (c.ev _ ((isClopen_discrete {b | ¬ b = true}).preimage (continuous_apply j)))
    (h j)

def shadow (K : Set Bits) (n : ℕ) : Set Bits :=
  {y | ∃ x ∈ K, pre n y = pre n x}

lemma shadow_clopen (K : Set Bits) (n : ℕ) : IsClopen (shadow K n) :=
  clopen n (fun s => ∃ x ∈ K, s = pre n x)

lemma Charts.shadow_hp (K : Set Bits) {ε : ℝ} (h : c.lim.toMeasure.real Kᶜ < ε) (n : ℕ) :
    ∀ᶠ b in U, HP (μ b) ε (fun y => X b y ∈ shadow K n) := by
  have sub : (shadow K n)ᶜ ⊆ Kᶜ := fun y hy hk => hy ⟨y, hk, rfl⟩
  exact ((c.ev _ (shadow_clopen K n).compl).eventually_lt_const
    ((measureReal_mono sub).trans_lt h)).mono fun _ e => e.le

end

lemma bits_frequent {μ : Measure Bits} [IsFiniteMeasure μ]
    {δ : ℝ} (h : ∀ j, HP μ δ (fun x => x j = true)) :
    HP μ δ (fun x => ∃ᶠ j in atTop, x j = true) := by
  simp only [frequently_atTop]
  exact hp_all (fun n => (h n).mono fun _ hx => ⟨n, le_rfl, hx⟩)
    (fun _ _ mn _ ⟨j, nj, hj⟩ => ⟨j, mn.trans nj, hj⟩)

private lemma compact_bits (μ : Measure Bits) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : δ < 1) (h : ∀ j, HP μ δ (fun x => x j = true)) :
    ∃ K : Set Bits, IsCompact K ∧ (∀ x ∈ K, ∃ᶠ j in atTop, x j = true) ∧ 0 < μ.real K := by
  obtain ⟨A, hA, hp, hin⟩ := HP.inner_iff.mp (bits_frequent h)
  have pa : 0 < μ A := ENNReal.toReal_pos_iff.mp ((sub_pos.mpr hδ).trans_le hp) |>.1
  obtain ⟨K, hsub, hK, pk⟩ := hA.exists_lt_isCompact pa
  exact ⟨K, hK, fun x hx => hin x (hsub hx),
    ENNReal.toReal_pos pk.ne' (measure_ne_top _ _)⟩

lemma peak {S : ℕ → Type*} [∀ b, MeasurableSpace (S b)]
    (μ : ∀ b, Measure (S b)) [∀ b, IsProbabilityMeasure (μ b)]
    (X : ∀ b, S b → Bits) (hx : ∀ b, AEMeasurable (X b) (μ b))
    (U : Ultrafilter ℕ) {δ : ℝ} (hδ : δ < 1)
    (h : ∀ j, ∀ᶠ b in (U : Filter ℕ), HP (μ b) δ (fun a => X b a j = true)) :
    ∃ K : Set Bits, IsCompact K ∧ (∀ x ∈ K, ∃ᶠ j in atTop, x j = true) ∧
      ∃ ε < 1, ∀ n, ∀ᶠ b in (U : Filter ℕ),
        HP (μ b) ε (fun a => ∃ x ∈ K, pre n (X b a) = pre n x) := by
  obtain ⟨c⟩ := charted (U := U) hx
  obtain ⟨K, hK, hi, pk⟩ := compact_bits c.lim.toMeasure hδ (c.marginal h)
  obtain ⟨ε, hε, hε'⟩ := exists_between (sub_lt_self 1 pk)
  exact ⟨K, hK, hi, ε, hε', c.shadow_hp _ (by rwa [measureReal_compl hK.measurableSet, probReal_univ])⟩

lemma bits_of_hp {S : ℕ → Type*} [∀ b, MeasurableSpace (S b)] (μ : ∀ b, Measure (S b))
    (P : ∀ b, ℕ → S b → Prop) {l : Filter ℕ} {δ : ℝ}
    (h : ∀ j, ∀ᶠ b in l, HP (μ b) δ (P b j)) :
    ∃ X : ∀ b, S b → Bits, (∀ b, AEMeasurable (X b) (μ b)) ∧
      (∀ j, ∀ᶠ b in l, HP (μ b) δ (fun a => X b a j = true)) ∧
      ∀ b j a, X b a j = true → P b j a := by
  classical
  have events (b j : ℕ) : ∃ A, MeasurableSet A ∧
      (HP (μ b) δ (P b j) → HP (μ b) δ (· ∈ A)) ∧ ∀ a ∈ A, P b j a := by
    by_cases hp : HP (μ b) δ (P b j)
    · obtain ⟨A, hA, hpA, hin⟩ := hp.inner
      exact ⟨A, hA, fun _ => hpA, hin⟩
    · exact ⟨∅, .empty, (fun e => False.elim (hp e)), fun _ => False.elim⟩
  choose A hA hp hin using events
  refine ⟨fun b a j => if a ∈ A b j then true else false, ?_, ?_, ?_⟩
  · intro b
    apply Measurable.aemeasurable
    exact measurable_pi_iff.mpr fun j => measurable_const.ite (hA b j) measurable_const
  · intro j
    filter_upwards [h j] with b hb
    simpa using hp b j hb
  · simpa using hin

end Lockwork

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
