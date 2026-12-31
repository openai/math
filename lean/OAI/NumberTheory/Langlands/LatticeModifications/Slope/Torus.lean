module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Fan
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Fold

/-!
# Torus child estimate

Test a line from generic digits approximating the infimum. Make the
chosen torus child's digits occur at one hole; zeros of each digit at
other holes. The star mean gives the simplex inequality directly;
continue by concavity.

-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Set Filter Topology

variable {α X Y K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {P : Pit α X Y} {p : Y → ℝ} {W : P.Window K} {d : α → ℝ}

-- prescribe the would-be hole modulo residue
private lemma plan {r : ℝ} (hr : 0 < r) {a s : K} (ha : ‖a‖ = r)
    (hs : ‖s‖ = 1) (hs' : ‖s - 1‖ = 1) :
    ∃ c, ‖c‖ = r ∧ ∀ g : K, ‖g - c‖ < r →
      ∃ h, ‖h - s‖ < 1 ∧ g + (a - g) * h = 0 := by
  let c := a * s / (s - 1)
  have ne : s - 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hs']; exact one_ne_zero)
  have eq : c * (s - 1) = a * s := div_mul_cancel₀ _ ne
  have eq' : (c - a) * (s - 1) = a := by rw [sub_mul, eq]; ring
  refine ⟨c, by simp [c, ha, hs, hs'], ?_⟩
  intro g hg
  have cg : ‖g - a‖ = r :=
    ueq (by simpa using hg : ‖(g-a) - (c-a)‖ < r)
      (by simpa [hs', ha] using congrArg norm eq')
  have ne' : g - a ≠ 0 := norm_ne_zero_iff.mp (by rw [cg]; exact hr.ne')
  refine ⟨g / (g - a), ?_, ?_⟩
  · have : g - s * (g - a) = -((g - c) * (s - 1)) := by rw [sub_mul (a := g), eq]; ring
    rw [div_sub' ne', mul_comm _ s, this, norm_div, norm_neg, norm_mul, hs', cg, mul_one]
    exact (div_lt_one hr).mpr hg
  · rw [← neg_sub g a, neg_mul, mul_div_cancel₀ _ ne', add_neg_cancel]

private lemma ureplace {x y z : K} (h : ‖x - y‖ < 1) (he : ‖y - z‖ = 1) :
    ‖x - z‖ = 1 :=
  ueq (by simpa using h) he

private def opt {Z : Type} (x : Z) (f : α → Z) : Option α → Z
  | none => x
  | some i => f i

variable [Fintype α] [DecidableEq α] [IsAlgClosed K] {x : X} {a : α → K}

private def dirs : Option α → α → ℝ := opt 1 (fun i => Pi.single i 1)

private lemma plan_all (ha : ∀ i, ‖a i‖ = W.r d i) :
    ∃ c : α → K, (∀ i, ‖c i‖ = W.r d i) ∧
      ∀ g : α → K, (∀ i, ‖g i - c i‖ < W.r d i) →
        Nonempty (Spokes W d 1 dirs g (opt a (fun _ => 0))) := by
  obtain ⟨s, hs, sep⟩ := many (K := K) (α := α)
  choose c hc hc' using fun i => plan (W.r_pos _ _) (ha i) (hs i).1 (hs i).2
  refine ⟨c, hc, fun g hg => ?_⟩
  choose h near zero using fun i => hc' i _ (hg i)
  have right i := ureplace (near i) (hs i).2
  refine ⟨⟨a - g, opt 1 h, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i => usub (ha i).le (ueq (hg i) (hc i)).le
  · simp
  · rintro (_|i)
    · exact norm_one
    · exact ueq (near i) (hs i).1
  · rintro (_|i) (_|j) hne
    · contradiction
    · rw [norm_sub_rev]; exact right j
    · exact right i
    · apply ureplace (near i)
      rw [norm_sub_rev]
      exact ureplace (near j) (sep (by rintro rfl; contradiction))
  · rintro (_|j) i e
    · simp [opt]
    · have : i = j := by
        by_contra ne
        simp [dirs, opt, Pi.single_eq_of_ne ne] at e
      subst j
      exact zero i

private def deficit (W : P.Window K) (p : Y → ℝ) (d : α → ℝ) (t : ℝ) :=
  ((Fintype.card α : ℝ) + 1) * P.value p W.x d -
    P.value p W.x (d - t • (1 : α → ℝ)) -
    ∑ i, P.value p W.x (d + Pi.single i t)

private lemma short (hp : P.Regular K p) (comp : W.Compared p) (full : W.Full)
    (hd : d ∈ W.band) (hx : W.Roots x a) (ha : ∀ i, ‖a i‖ = W.r d i)
    {t} (ht : Strict K t) (hs : Space W d t) :
    P.value p x (d + t • (1 : α → ℝ)) - P.value p W.x d ≤ deficit W p d t := by
  obtain ⟨c, hc, sp⟩ := plan_all ha
  let y : Option α → X := opt x (fun _ => W.x)
  have test := fan hp comp full hd ht hs bits_one (w := dirs)
    (by rintro (_|j); exact bits_one; exact bits_single j)
    W.roots_zero (by simp) (x' := y) (target := opt a (fun _ => 0))
    (by rintro (_|j); exact hx; exact W.roots_zero)
    (by
      rintro (_|j) i
      · simpa [opt] using (ha i).le
      · simpa [opt] using (W.r_pos d i).le)
    (c := c) (fun i => by simpa using (hc i).le) sp
  rw [Fintype.sum_option, Fintype.card_option] at test
  simp [y, opt, dirs, ← Pi.single_smul] at test
  unfold deficit
  linarith

private lemma longer (hp : P.Regular K p) (hd : d ∈ P.D)
    {t η : ℝ} (ht : 0 < t) (h : t ≤ η)
    (hn : d - η • (1 : α → ℝ) ∈ P.D) (hpos : ∀ i, d + Pi.single i η ∈ P.D) :
    η * deficit W p d t ≤ t * deficit W p d η := by
  let f := P.value p W.x
  have conc : ConcaveOn ℝ P.D f := concave hp W.x
  have neg := prolong conc hd (v := -(1 : α → ℝ))
    (by simpa [sub_eq_add_neg] using hn) ht.le h (ht.trans_le h)
  simp only [smul_neg, ← sub_eq_add_neg] at neg
  have pos i :
      t * (f (d + Pi.single i η) - f d) ≤ η * (f (d + Pi.single i t) - f d) := by
    simpa [← Pi.single_smul] using prolong conc hd (v := Pi.single i 1)
      (by simpa [← Pi.single_smul] using hpos i) ht.le h (ht.trans_le h)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pos i)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at sum
  unfold deficit
  dsimp [f] at neg sum
  linarith only [neg, sum]

lemma torus (hp : P.Regular K p) (comp : W.Compared p) (full : W.Full)
    (hd : d ∈ W.band) (hx : W.Roots x a) (ha : ∀ i, ‖a i‖ = W.r d i)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hout : d + T • (1 : α → ℝ) ∈ P.D)
    (hn : d - η • (1 : α → ℝ) ∈ P.D) (hpos : ∀ i, d + Pi.single i η ∈ P.D) :
    P.value p x (d + T • (1 : α → ℝ)) ≤ P.value p W.x d +
      (((Fintype.card α : ℝ) + 1) * P.value p W.x d -
        P.value p W.x (d - η • (1 : α → ℝ)) -
        ∑ i, P.value p W.x (d + Pi.single i η)) * T / η := by
  obtain ⟨t, ht, hs, _, hle⟩ := ((small K).and_eventually ((space hd).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min hT hη))))).exists
  obtain ⟨htT, htη⟩ := le_min_iff.mp hle
  have m := W.band_subset hd
  have out := prolong (concave hp x) m hout ht.pos.le htT hT
  rw [hx.central hd (fun i => (ha i).le)] at out
  rw [← sub_le_iff_le_add', le_div_iff₀ hη]
  change _ ≤ deficit W p d η * T
  apply le_of_mul_le_mul_left _ ht.pos
  linarith only [
    mul_le_mul_of_nonneg_left out hη.le,
    mul_le_mul_of_nonneg_left (short hp comp full hd hx ha ht hs) (mul_nonneg hη.le hT.le),
    mul_le_mul_of_nonneg_left (longer (W := W) hp m ht.pos htη hn hpos) hT.le]

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
