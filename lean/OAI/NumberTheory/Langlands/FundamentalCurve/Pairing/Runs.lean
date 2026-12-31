module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Reach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Fold

/-!
# Runs

Meromorphic sequences approximating a pair. On the panels we'll use,
there will be a *unique symbol class* given by a run simultaneously
written on one word, when the pair is aligned.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]
variable (L : Orders D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)
open Filter Topology

variable [Lattice P]
variable {L X}
variable {d : Deco X.base.unop}

/-- Running approximations on a support. -/
structure Running (r : Reach L X d) (s : L.S) (ρ : P) (ε : ℕ → ℝ) (t : K.T n) (p : P)
    (z : ℕ → Trop k d.Mer) : Prop where
  nonneg : 0 ≤ ρ
  fits : L.Fits s ρ
  pos i : 0 < ε i
  lim : Tendsto ε atTop (𝓝 0)
  approx i : ∃ E, Approx L X F m s t p (ε i • ρ) (ε i) E ∧ r.eval s E = z i

/-- Approximation by a meromorphic sequence. -/
def Runs (r : Reach L X d) (t : K.T n) (p : P) (z : ℕ → Trop k d.Mer) : Prop :=
  ∃ s ρ ε, Running F m r s ρ ε t p z

/-- Standard error. -/
def toll (i : ℕ) : ℝ := 1 / ((i : ℝ)+1)

lemma toll_pos (i : ℕ) : 0 < toll i := by unfold toll; positivity

lemma toll_lim : Tendsto toll atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {F m} {r : Reach L X d} {s s' : L.S} {t t' : K.T n} {p p' ρ σ : P}
  {ε ε' : ℕ → ℝ} {z z' : ℕ → Trop k d.Mer}

namespace Running

lemma runs (h : Running F m r s ρ ε t p z) : Runs F m r t p z :=
  ⟨_, _, _, h⟩

lemma fit (h : Running F m r s ρ ε t p z) : L.Fits s p :=
  (h.approx 0).choose_spec.1.fit

variable [L.Law]

lemma res [NeZero n] (h : Running F m r s ρ ε t p z) (v : m.Valid) (hs : s ≤ s') :
    Running F m r s' ρ ε t p z :=
  ⟨h.nonneg, h.fits.mono hs, h.pos, h.lim, fun i => by
    obtain ⟨_,a,b⟩ := h.approx i
    exact ⟨_, a.res v hs, by rwa [r.eval_res]⟩⟩

lemma neg (h : Running F m r s ρ ε t p z) :
    Running F m r s ρ ε (-t) (-p) (-z) :=
  ⟨h.nonneg, h.fits, h.pos, h.lim, fun i => by
    obtain ⟨_,a,b⟩ := h.approx i
    exact ⟨_, a.neg, by rw [map_neg, b]; rfl⟩⟩

lemma add (h : Running F m r s ρ ε t p z) (h' : Running F m r s ρ ε' t' p' z') :
    Running F m r s ρ (ε+ε') (t+t') (p+p') (z+z') :=
  ⟨h.nonneg, h.fits, fun i => add_pos (h.pos i) (h'.pos i),
   by simpa using! h.lim.add h'.lim, fun i => by
    obtain ⟨_,a,b⟩ := h.approx i
    obtain ⟨_,a',b'⟩ := h'.approx i
    rw [Pi.add_apply, add_smul]
    exact ⟨_, a.add a', by rw [map_add, b, b']; rfl⟩⟩

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma aligns (h : Running F m r s ρ ε t p z) :
    Aligns L X F m s ρ t p := by
  refine ⟨h.nonneg, h.fits, fun δ hδ => ?_⟩
  obtain ⟨i,hi⟩ := (h.lim.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨_,a,_⟩ := h.approx i
  exact ⟨_, a.relax h.nonneg h.fits hi.le⟩

lemma mono (h : Running F m r s ρ ε t p z) (hf : L.Fits s σ) (hle : ρ ≤ σ) :
    Running F m r s σ ε t p z :=
  ⟨h.nonneg.trans hle, hf, h.pos, h.lim, fun i => by
    obtain ⟨_,a,b⟩ := h.approx i
    exact ⟨_, a.mono (hf.smul _) (smul_le_smul_of_nonneg_left hle (h.pos i).le) le_rfl, b⟩⟩

end Running

lemma Aligns.running (h : Aligns L X F m s ρ t p) (r : Reach L X d) :
    ∃ z, Running F m r s ρ toll t p z := by
  choose E a using fun i => h.approx _ (toll_pos i)
  exact ⟨_, h.nonneg, h.fits, toll_pos, toll_lim, fun i => ⟨_, a i, rfl⟩⟩

lemma Aligned.runs (h : Aligned L X F m t p) (r : Reach L X d) :
    ∃ z, Runs F m r t p z := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,a⟩ := h.running r
  exact ⟨_, a.runs⟩

namespace Runs
variable [L.Law]

lemma neg (h : Runs F m r t p z) : Runs F m r (-t) (-p) (-z) := by
  obtain ⟨_,_,_,a⟩ := h
  exact a.neg.runs

lemma zero : Runs F m r 0 0 0 :=
  ⟨⊥, 0, toll, le_rfl, .zero, toll_pos, toll_lim, fun i => by
    rw [smul_zero]
    exact ⟨0, Approx.zero.monoε (toll_pos i).le, map_zero _⟩⟩

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma aligned (h : Runs F m r t p z) : Aligned L X F m t p := by
  obtain ⟨_,_,_,a⟩ := h
  exact a.aligns.aligned

lemma add [NeZero n] (h : Runs F m r t p z) (h' : Runs F m r t' p' z') (v : m.Valid) :
    Runs F m r (t+t') (p+p') (z+z') := by
  obtain ⟨s,_,_,a⟩ := h
  obtain ⟨s',_,_,b⟩ := h'
  replace a := a.res v (le_sup_left (b := s'))
  replace b := b.res v (le_sup_right (a := s))
  have hf := a.fits.add b.fits
  exact ((a.mono hf (le_add_of_nonneg_right b.nonneg)).add
    (b.mono hf (le_add_of_nonneg_left a.nonneg))).runs

lemma sub [NeZero n] (h : Runs F m r t p z) (h' : Runs F m r t' p' z') (v : m.Valid) :
    Runs F m r (t-t') (p-p') (z-z') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg v

lemma smul (h : Runs F m r t p z) {a : ℝ} {q : ℕ → ℚ}
    (ha : Tendsto (fun i => (q i : ℝ)) atTop (𝓝 a)) :
    Runs F m r (a • t) (a • p) (fun i => q i • z i) := by
  obtain ⟨s,ρ,ε,h⟩ := h
  have hf := h.fits.add h.fit.abs
  let δ : ℕ → ℝ := fun i =>
    |(q i : ℝ)| * ε i + (|(q i : ℝ)-a| + dist ((q i : ℝ) • t) (a • t)) + toll i
  refine ⟨s, _, δ, add_nonneg h.nonneg (abs_nonneg _), hf, fun i => ?_, ?_, fun i => ?_⟩
  · unfold δ
    have := h.pos i
    have := toll_pos i
    positivity
  · have ht := (ha.smul (tendsto_const_nhds (x := t))).dist
      (tendsto_const_nhds (x := a • t))
    simpa [δ] using ((ha.abs.mul h.lim).add
      (((ha.sub (tendsto_const_nhds (x := a))).abs).add ht)).add toll_lim
  · obtain ⟨_,w,e⟩ := h.approx i
    have ep := h.pos i
    have tp := toll_pos i
    refine ⟨_, (w.smul (q i)).weaken (h.fit.smul a) (hf.smul _) ?_ ?_, by rw [map_smul, e]⟩
    · rw [← sub_smul, smul_smul, smul_add, add_comm]
      apply add_le_add
      · apply smul_le_smul_of_nonneg_right _ h.nonneg
        dsimp [δ]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) tp.le
      · refine (abs_smul_le' ..).trans (smul_le_smul_of_nonneg_right ?_ (abs_nonneg _))
        dsimp [δ]
        exact le_add_of_le_of_nonneg ((le_add_of_nonneg_right dist_nonneg).trans
          (le_add_of_nonneg_left (by positivity))) tp.le
    · exact le_add_of_le_of_nonneg (add_le_add le_rfl
        (le_add_of_nonneg_left (abs_nonneg _))) tp.le

end Runs

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
