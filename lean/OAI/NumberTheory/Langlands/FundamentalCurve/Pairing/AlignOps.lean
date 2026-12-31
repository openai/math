module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Approx

/-!
# Closure of alignment

Fixed-support alignment is additive and stable for limits controlled by the
envelope. Alignment (unspecified supports) is linear.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]
variable {L : Orders D P} {X : D.Test} {F : Panel K b X.base.unop} {m : Metering K}
variable {s s' : L.S} {x y : K.TRaw b} {t t' : K.T n} {p p' e e' ρ σ : P} {ε ε' : ℝ}
variable {E E' : Trop k (L.O s X)}
variable [Lattice P]

namespace Aligns

lemma aligned (h : Aligns L X F m s ρ t p) : Aligned L X F m t p :=
  ⟨_, _, h⟩

lemma fit (h : Aligns L X F m s ρ t p) : L.Fits s p := by
  obtain ⟨_,h'⟩ := h.approx 1 one_pos
  exact h'.fit

variable [L.Law]

lemma res [NeZero n] (h : Aligns L X F m s ρ t p) (v : m.Valid) (hs : s ≤ s') :
    Aligns L X F m s' ρ t p := by
  refine ⟨h.nonneg, h.fits.mono hs, fun ε hε => ?_⟩
  obtain ⟨_,h'⟩ := h.approx ε hε
  exact ⟨_,h'.res v hs⟩

lemma neg (h : Aligns L X F m s ρ t p) : Aligns L X F m s ρ (-t) (-p) := by
  refine ⟨h.nonneg, h.fits, fun ε hε => ?_⟩
  obtain ⟨_,h'⟩ := h.approx ε hε
  exact ⟨_,h'.neg⟩

lemma add (h : Aligns L X F m s ρ t p) (h' : Aligns L X F m s ρ t' p') :
    Aligns L X F m s ρ (t+t') (p+p') := by
  refine ⟨h.nonneg, h.fits, fun ε hε => ?_⟩
  obtain ⟨E,w⟩ := h.approx (ε/2) (half_pos hε)
  obtain ⟨E',w'⟩ := h'.approx (ε/2) (half_pos hε)
  have H := w.add w'
  rw [← add_smul, add_halves] at H
  exact ⟨_, H⟩

lemma sub (h : Aligns L X F m s ρ t p) (h' : Aligns L X F m s ρ t' p') :
    Aligns L X F m s ρ (t-t') (p-p') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma zero (hρ : 0 ≤ ρ) (hf : L.Fits s ρ) : Aligns L X F m s ρ 0 0 :=
  ⟨hρ, hf, fun _ h => ⟨0, Approx.zero.mono (hf.smul _) (smul_nonneg h.le hρ) h.le⟩⟩

lemma mono (h : Aligns L X F m s ρ t p) (hf : L.Fits s σ) (hle : ρ ≤ σ) :
    Aligns L X F m s σ t p := by
  refine ⟨h.nonneg.trans hle, hf, fun ε hε => ?_⟩
  obtain ⟨_,w⟩ := h.approx ε hε
  exact ⟨_, w.mono (hf.smul _) (smul_le_smul_of_nonneg_left hle hε.le) le_rfl⟩

/-- Two error tolerances. -/
lemma approx₂ (h : Aligns L X F m s ρ t p)
    (ε ε' : ℝ) (hε : 0 < ε) (hε' : 0 < ε') :
    ∃ E, Approx L X F m s t p (ε • ρ) ε' E := by
  obtain ⟨_,w⟩ := h.approx (min ε ε') (lt_min hε hε')
  exact ⟨_, w.mono (h.fits.smul _)
    (smul_le_smul_of_nonneg_right (min_le_left ..) h.nonneg) (min_le_right ..)⟩

lemma mono_scale (h : Aligns L X F m s ρ t p) (hσ : 0 ≤ σ) (hf : L.Fits s σ)
    (c : ℝ) (hc : ρ ≤ c • σ) :
    Aligns L X F m s σ t p := by
  refine ⟨hσ,hf,fun ε hε => ?_⟩
  let a := max c 1
  have ha : 0 < a := one_pos.trans_le (le_max_right ..)
  obtain ⟨_,w⟩ := h.approx₂ (ε/a) ε (by positivity) hε
  refine ⟨_, w.mono (hf.smul _) ?_ le_rfl⟩
  have g : ρ ≤ a • σ :=
    hc.trans (smul_le_smul_of_nonneg_right (le_max_left ..) hσ)
  apply (smul_le_smul_of_nonneg_left g (div_nonneg hε.le ha.le)).trans
  rw [smul_smul, div_mul_cancel₀ _ ha.ne']

lemma qsmul (h : Aligns L X F m s ρ t p) (q : ℚ) :
    Aligns L X F m s ρ ((q : ℝ) • t) ((q : ℝ) • p) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using zero (F := F) (m := m) h.nonneg h.fits
  refine ⟨h.nonneg, h.fits, fun ε hε => ?_⟩
  have hq' : 0 < |(q : ℝ)| := by positivity
  obtain ⟨_,w⟩ := h.approx _ (div_pos hε hq')
  have a := w.smul q
  rw [smul_smul, mul_div_cancel₀ _ hq'.ne'] at a
  exact ⟨_,a⟩

lemma closed
    (h : ∀ ε : ℝ, 0 < ε → ∃ u q,
      Aligns L X F m s ρ u q ∧ dist u t ≤ ε ∧ |q-p| ≤ ε • ρ) :
    Aligns L X F m s ρ t p := by
  obtain ⟨_,_,a,_⟩ := h 1 one_pos
  refine ⟨a.nonneg, a.fits, fun ε hε => ?_⟩
  obtain ⟨u,q,b,hu,hq⟩ := h (ε/2) (half_pos hε)
  obtain ⟨_,w⟩ := b.approx (ε/2) (half_pos hε)
  have hf := (a.fits.smul (ε/2)).of_abs_le (hq.trans (le_abs_self _))
  have hp : L.Fits s p := by simpa using b.fit.sub hf
  refine ⟨_, w.weaken hp (a.fits.smul ε) ?_ (by linarith)⟩
  exact (add_le_add_left hq _).trans (by rw [← add_smul, add_halves])

lemma smul (h : Aligns L X F m s ρ t p) {c : ℝ} (hc : |p| ≤ c • ρ) (a : ℝ) :
    Aligns L X F m s ρ (a • t) (a • p) := by
  apply closed
  intro ε hε
  let M := max 1 (max c ‖t‖)
  have hm : 0 < M := one_pos.trans_le (le_max_left ..)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < a + ε/M from lt_add_of_pos_right _ (by positivity))
  have hb : |(q : ℝ) - a| * M ≤ ε := by
    rw [abs_of_pos (sub_pos.mpr hq), ← le_div_iff₀ hm]
    linarith
  refine ⟨_, _, h.qsmul q, ?_, ?_⟩
  · rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right ..)) (abs_nonneg _)) hb
  · rw [← sub_smul]
    refine (abs_smul_le' ..).trans ((smul_le_smul_of_nonneg_left hc (abs_nonneg _)).trans ?_)
    rw [smul_smul]
    apply smul_le_smul_of_nonneg_right _ h.nonneg
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left ..)) (abs_nonneg _)) hb

lemma smul_enlarge (h : Aligns L X F m s ρ t p) (a : ℝ) :
    Aligns L X F m s (ρ + |p|) (a • t) (a • p) := by
  have h' := h.mono (h.fits.add h.fit.abs) (le_add_of_nonneg_right (abs_nonneg _))
  exact h'.smul (c := 1) (by simpa using h.nonneg) a

lemma sum (hρ : 0 ≤ ρ) (hf : L.Fits s ρ)
    {ι : Type*} {S : Finset ι} {t : ι → K.T n} {p : ι → P}
    (h : ∀ i ∈ S, Aligns L X F m s ρ (t i) (p i)) :
    Aligns L X F m s ρ (∑ i ∈ S, t i) (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero hρ hf
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Aligns

variable [L.Law]

namespace Aligned
lemma neg (h : Aligned L X F m t p) : Aligned L X F m (-t) (-p) := by
  obtain ⟨_,_,w⟩ := h
  exact w.neg.aligned

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma zero : Aligned L X F m 0 0 :=
  ⟨⊥, 0, .zero le_rfl .zero⟩

lemma smul (h : Aligned L X F m t p) (a : ℝ) : Aligned L X F m (a • t) (a • p) := by
  obtain ⟨_,_,w⟩ := h
  exact (w.smul_enlarge a).aligned

variable [NeZero n]

lemma add (h : Aligned L X F m t p) (h' : Aligned L X F m t' p') (v : m.Valid) :
    Aligned L X F m (t+t') (p+p') := by
  obtain ⟨s,_,w⟩ := h
  obtain ⟨s',_,w'⟩ := h'
  have a := w.res v (le_sup_left (b := s'))
  have b := w'.res v (le_sup_right (a := s))
  have f := a.fits.add b.fits
  exact ((a.mono f (le_add_of_nonneg_right b.nonneg)).add
    (b.mono f (le_add_of_nonneg_left a.nonneg))).aligned

lemma sub (h : Aligned L X F m t p) (h' : Aligned L X F m t' p') (v : m.Valid) :
    Aligned L X F m (t-t') (p-p') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg v

end Aligned

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] [NeZero n]

variable (L X F m) in
/-- Vector subspace of aligned pairs. -/
def alignedSubmodule (v : m.Valid) : Submodule ℝ (K.T n × P) where
  carrier := {z | Aligned L X F m z.1 z.2}
  zero_mem' := Aligned.zero
  add_mem' a b := Aligned.add a b v
  smul_mem' c _ a := Aligned.smul a c

lemma mem_alignedSubmodule (v : m.Valid) (z) :
    z ∈ alignedSubmodule L X F m v ↔ Aligned L X F m z.1 z.2 :=
  Iff.rfl

lemma Aligned.sum (v : m.Valid)
    {ι : Type*} {S : Finset ι} {t : ι → K.T n} {p : ι → P}
    (h : ∀ i ∈ S, Aligned L X F m (t i) (p i)) :
    Aligned L X F m (∑ i ∈ S, t i) (∑ i ∈ S, p i) := by
  have : ∑ i ∈ S, (t i, p i) ∈ alignedSubmodule L X F m v :=
    Submodule.sum_mem _ h
  simpa only [Prod.fst_sum, Prod.snd_sum] using (mem_alignedSubmodule v _).mp this

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
