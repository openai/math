module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Fan
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Fold

/-!
# The grid slope

At a coordinate seam, fan over all children in that coordinate to get
the weighted normal estimate after summing all labels. Hence the sum
function admits all simultaneous folds. Continue using concavity.

-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Set Filter Topology

variable {α X Y K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {P : Pit α X Y} {p : Y → ℝ} {W : P.Window K} {d : α → ℝ}

variable [IsAlgClosed K] [DecidableEq α]

private lemma plan {ι : Type} [Fintype ι] (i : α)
    (a : α → K) (target : ι → α → K)
    (hz : ∃ z : K, ‖z‖ = W.r d i) (ha : ∀ j, ‖target j i - a i‖ ≤ W.r d i)
    (sep : Pairwise fun j k => ‖target j i - target k i‖ = W.r d i) :
    ∃ c : α → K, (∀ k, ‖c k - a k‖ ≤ W.r d k) ∧
      ∀ g : α → K, (∀ k, ‖g k - c k‖ < W.r d k) →
        Nonempty (Spokes W d (Pi.single i 1) (fun _ => Pi.single i 1) g target) := by
  have pos := W.r_pos d i
  obtain ⟨x,hx,hx'⟩ := avoid pos hz ha
  let c := a + Pi.single i x
  refine ⟨c, ?_, ?_⟩
  · intro k
    rcases eq_or_ne k i with rfl|hne
    · simpa [c]
    · simpa [c, Pi.single_eq_of_ne hne] using (W.r_pos d k).le
  intro g hg
  obtain ⟨z,hz⟩ := hz
  have ne := norm_pos_iff.mp (pos.trans_eq hz.symm)
  refine ⟨⟨Pi.single i z, fun j => (target j i - g i) / z, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    rcases eq_or_ne k i with rfl|hne
    · simpa using hz.le
    · simpa [Pi.single_eq_of_ne hne] using (W.r_pos d k).le
  · intro k hk
    by_cases e : k = i
    · simp [e] at hk
    · exact Pi.single_eq_of_ne e _
  · intro j
    have hc : ‖c i - target j i‖ = W.r d i := by
      simp only [c, Pi.add_apply, Pi.single_eq_same]
      convert hx' j using 2
      ring
    have eq : ‖g i - target j i‖ = W.r d i := ueq (by simpa using hg i) hc
    rw [norm_div, norm_sub_rev, eq, hz, div_self pos.ne']
  · intro j k hjk
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, sep hjk, hz, div_self pos.ne']
  · intro j k hk
    by_cases e : k = i
    · rw [e, Pi.single_eq_same, mul_div_cancel₀ _ ne, add_sub_cancel]
    · simp [Pi.single_eq_of_ne e] at hk

variable [Fintype α] {q : α → ℕ}

open Function (update)

private lemma one_label (hp : P.Regular K p) (comp : W.Compared p) (full : W.Full)
    (hd : d ∈ W.band) (G : W.Grid d q) {e} (he : e ∈ W.band) {t}
    (ht : Strict K t) (hs : Space W e t) (i : α) (hi : e i = d i)
    (l : ∀ k, Fin (q k)) :
    P.value p (G.child l) (e - Pi.single i t) +
      ∑ j, P.value p (G.child (update l i j)) (e + Pi.single i t) ≤
      (1 + q i : ℝ) * P.value p (G.child l) e := by
  let a k := G.a k (l k)
  let target j k := G.a k ((update l i j) k)
  have eq : W.r e i = W.r d i := by simp [Pit.Window.r, hi]
  have close j k : ‖target j k - a k‖ ≤ W.r e k := by
    by_cases hk : k = i
    · subst k; rw [eq]; exact usub (G.inside i _) (G.inside i _)
    · simpa [target, a, hk] using (W.r_pos e k).le
  have sep : Pairwise fun j k => ‖target j i - target k i‖ = W.r e i := by
    intro j k hjk
    rw [eq]
    simpa [target, Pit.Window.r] using G.sep i hjk
  obtain ⟨c,hc,hsp⟩ := plan i a target (eq.symm ▸ G.depth i) (fun j => close j i) sep
  simpa [← Pi.single_smul] using
    fan hp comp full he ht hs (bits_single i) (fun _ => bits_single i) (G.roots l)
      (fun k => (G.inside k _).trans (W.r_small hd k))
      (fun j => G.roots (update l i j)) close hc hsp

private lemma reset (i : α) (f : (∀ k, Fin (q k)) → ℝ) :
    ∑ l, ∑ j, f (update l i j) = (q i : ℝ) * ∑ l, f l := by
  let swap (p : (∀ k, Fin (q k)) × Fin (q i)) := (update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨l,j⟩
    simp [swap]
  have eq := Equiv.sum_comp inv.toPerm (fun p => f p.1)
  change ∑ p, f (swap p).1 = _ at eq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  simpa [swap, ← Finset.mul_sum] using eq

private def total (G : W.Grid d q) (p : Y → ℝ) (z : α → ℝ) :=
  ∑ l, P.value p (G.child l) (d + z)

private lemma cusp (hp : P.Regular K p) (comp : W.Compared p) (full : W.Full)
    (hd : d ∈ W.band) (G : W.Grid d q) {z} (he : d + z ∈ W.band) (i : α) (hi : z i = 0) :
    Cusp (total G p) z i (q i) := by
  refine ((small K).and_eventually (space he)).mono ?_
  rintro t ⟨ht,hs⟩
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun l _ => one_label hp comp full hd G he ht hs i (by simp [hi]) l)
  rw [Finset.sum_add_distrib,
    reset i (fun l => P.value p (G.child l) ((d+z) + (Pi.single i t : α → ℝ))), ← Finset.mul_sum] at h
  rw [add_comm]
  simpa [total, ← add_assoc, ← add_sub_assoc] using h

private lemma across_total (hp : P.Regular K p) (comp : W.Compared p) (full : W.Full)
    (hd : d ∈ W.band) (G : W.Grid d q) {w : α → ℝ} (hw : 0 ≤ w) {T s : ℝ}
    (hT : 0 < T) (hs : 0 < s)
    (hout : d + T • (fun i => q i * w i) ∈ P.D) (hin : d - s • w ∈ P.D) :
    s * (total G p (T • (fun i => q i * w i)) - total G p 0) ≤
      T * (total G p 0 - total G p (-(s • w))) := by
  have c : Continuous fun z => d + z := continuous_const.add continuous_id
  refine across (q := fun i => q i) ?_ ?_ (P.open_D.preimage c) ?_ ?_ ?_
    hw hT hs hout hin
  · intro i; change 1 ≤ (q i : ℝ); exact_mod_cast (G.pos i)
  · simpa using W.band_subset hd
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    unfold total
    unfold ContinuousAt
    apply tendsto_finsetSum
    exact fun _ _ => (value_cont hp hz).comp c.continuousAt
  · refine ⟨P.convex_D.translate_preimage_right d, ?_⟩
    intro x hx y hy a b ha hb hab
    have e : d + (a • x + b • y) = a • (d+x) + b • (d+y) := by
      rw [smul_add, smul_add, add_add_add_comm _ (a • x) (b • d) _, ← add_smul, hab, one_smul]
    simp only [total, Finset.smul_sum, ← Finset.sum_add_distrib, e]
    exact Finset.sum_le_sum fun l _ => (concave hp (G.child l)).2 hx hy ha hb hab
  · have : ∀ᶠ z in 𝓝 0, d + z ∈ W.band :=
      c.continuousAt (W.open_band.mem_nhds (by simpa))
    exact this.mono fun _ he => cusp hp comp full hd G he

omit [DecidableEq α] in
lemma grid (hp : P.Regular K p) (comp : W.Compared p) (full : W.Full)
    (hd : d ∈ W.band) (G : W.Grid d q) (w : α → ℝ) (hw : 0 ≤ w) {T τ : ℝ}
    (hT : 0 < T) (hτ : 0 < τ)
    (hout : d + T • (fun i => q i * w i) ∈ P.D) (hin : d - τ • w ∈ P.D) :
    ∃ l, P.value p (G.child l) (d + T • (fun i => q i * w i)) ≤ P.value p W.x d +
      (P.value p W.x d - P.value p W.x (d - τ • w)) * T / τ := by
  classical
  have c : Continuous (fun s : ℝ => d - s • w) := by fun_prop
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, d - s • w ∈ W.band :=
    c.continuousWithinAt (W.open_band.mem_nhds (by simpa))
  obtain ⟨s,hsd,hs,hle⟩ := (he.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hτ))).exists
  have total_le := across_total hp comp full hd G hw hT hs hout (W.band_subset hsd)
  simp only [total, add_zero, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.mul_sum] at total_le
  have : Nonempty (∀ i, Fin (q i)) := ⟨fun i => ⟨0, G.pos i⟩⟩
  obtain ⟨l,_,h⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total_le
  have same := (G.roots l).central (p := p) hsd (fun i =>
    (G.inside i (l i)).trans (W.r_le (d := d - s • w) (e := d)
      (by simpa using mul_nonneg hs.le (hw i))))
  rw [same, (G.roots l).central hd (fun i => G.inside i _)] at h
  have more := prolong (concave hp W.x) (W.band_subset hd) (v := -w)
    (by simpa [sub_eq_add_neg] using hin) hs.le hle hτ
  simp only [smul_neg, ← sub_eq_add_neg] at more
  use l
  rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left h hτ.le, mul_le_mul_of_nonneg_left more hT.le]

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
