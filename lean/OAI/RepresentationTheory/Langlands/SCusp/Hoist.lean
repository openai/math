module

public import OAI.RepresentationTheory.Langlands.SCusp.Depth
public import OAI.RepresentationTheory.Langlands.SCusp.ResidueMatrix.SplitMatrix
public import OAI.RepresentationTheory.Langlands.SCusp.Shed

/-!
# Moving a block
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]

open ResidueMatrix Filter Topology

def hoist (b : n → Bool) (w : n → ℝ) (s : ℝ) (i : n) : ℝ :=
  if b i then w i else w i + s

namespace Hoist

variable {b : n → Bool} {w : n → ℝ} {s r t : ℝ} {i j : n}

omit [Fintype n] [DecidableEq n] in
lemma rest : hoist b w 0 = w := funext fun _ => by simp [hoist]

omit [Fintype n] [DecidableEq n] in
lemma still (h : b i = b j) :
    cost (hoist b w s) (hoist b w s) t i j = cost w w t i j := by
  simp only [cost, hoist,h]; split <;> ring

omit [Fintype n] [DecidableEq n] in
lemma rising (h : b j ≤ b i) (hs : s ≤ r) :
    cost (hoist b w s) (hoist b w s) t i j ≤ cost (hoist b w r) (hoist b w r) t i j := by
  cases hi : b i <;> cases hj : b j <;>
    simp only [cost,hoist,hi,hj] at * <;> simp <;> first | contradiction | linarith

omit [Fintype n] [DecidableEq n] in
lemma falling (h : b i < b j) :
    cost (hoist b w s) (hoist b w s) t i j = cost w w t i j - s := by
  cases hi : b i <;> cases hj : b j <;> simp_all [cost,hoist] <;> first | contradiction | ring


omit [DecidableEq n] in
lemma nearby (b : n → Bool) (w : n → ℝ) (s t : ℝ) :
    ∀ᶠ r in 𝓝 s, Near K (hoist b w s) t (hoist b w r) t := by
  have hc : Continuous (hoist b w) := by
    refine continuous_pi fun i => ?_
    unfold hoist
    split <;> fun_prop
  exact ((hc.prodMk continuous_const).tendsto s).eventually (near_eventually K _ t)

variable {Y : M n (resField K)} {π : SmRep (GP n K)}
    {v : π} {p : Pulse (resField K)}

omit [LocalFld K] in
lemma ready (hf : Fork b Y) (h : Ready w t Y) :
    Ready (hoist b w s) t Y := by
  intro i j hn
  rw [← integral_iff,still (hf.diagonal i j hn),integral_iff]
  exact h i j hn

lemma phase (hf : Fork b Y) {g : GP n K} {a d}
    (hs : Leap (hoist b w s) t g a) (hr : Leap (hoist b w r) t g d) :
    flick p Y a = flick p Y d := by
  suffices ∀ i, (Y * a) i i = (Y * d) i i from
    congrArg p.ψ (Finset.sum_congr rfl (fun i _ => this i))
  intro i
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hn : Y i j = 0
  · simp [hn]
  · have h := hs.film j i
    have k := hr.film j i
    rw [still (hf.diagonal i j hn).symm] at h k
    rw [h.unique k]

lemma press (hf : Fork b Y) (hn : Near K (hoist b w s) t (hoist b w r) t)
    (hs : Ringing p (hoist b w s) t Y v) : Ringing p (hoist b w r) t Y v := by
  intro g a hg
  obtain ⟨d,hd⟩ := hn.back hg.film
  rw [hs hd,phase hf hd hg]

/-- Testing single entries that have stayed level or gotten more stringent. -/
lemma lower (hf : Fork b Y) (hy : Ready w (-t) Y)
    (ht : 0 < t) (hr : r ≤ s)
    (hv : Ringing p (hoist b w r) t Y v)
    (hv' : StrictFixed (hoist b w s) t v)
    (Z : tray (hoist b w s) (-t) (resField K))
    (hz : Dapple.beam ht p Z v ≠ 0) : Lower b (Z.val - Y) := by
  intro i j hd
  by_contra! h
  apply hd
  rw [Matrix.sub_apply, sub_eq_zero]
  refine flick_detect p Z.property (ready hf hy) rfl fun e x => ?_
  obtain ⟨A,hs,zero⟩ := lift_ready (ready_single e x)
  obtain ⟨g,rfl⟩ := Leap.realize ht hs
  have k : Clears (hoist b w r) (hoist b w r) t (g.val - 1) := by
    apply clears_iff.mpr
    intro l m
    by_cases hj : j = l ∧ i = m
    · obtain ⟨rfl,rfl⟩ := hj
      exact (hs j i).le.trans ((radius_anti K).antitone (rising h hr))
    rw [zero l m (by simp [hj]), norm_zero]
    exact (radius_pos K _).le
  obtain ⟨a,ha⟩ := k
  rw [phase hf hs ha]
  have d := Dapple.beam_keeps ht p hv' Z hs (hv ha)
  rw [Dapple.beam_eigen ht p hv' Z hs] at d
  exact smul_left_injective ℂ hz d

end Hoist

end OAI.RepresentationTheory.Langlands.SCusp
