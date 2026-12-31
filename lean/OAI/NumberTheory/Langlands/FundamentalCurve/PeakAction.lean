module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.PeakSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Point.Law
import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Splitting at peaks

Action on a category with length. Acting on a positive-length object gives a normalized
row. Suppose an ultralimit of such rows is a peak. We prove:

* The peak values are multiplicative.
* The copies created by acting on these objects (along the filter) and all their subquotients
  give rows tending to the peak also (up to weights).

We work directly with numbers rather than forming ultraproduct categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Point Filter Topology
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Abel C] {I : Type*}

/-- Setup for splitting at peaks: ultrafilter `U`, weights `w`, action `S`, length `l`, compact
set `K` containing all normalized rows, row `p` a peak in `K`, itself attained as a limit. -/
structure PeakAction (U : Ultrafilter I) (w : I → ℝ) (S : ActionA C R.C)
    (l : Length C ℝ) (p : R.C → ℝ) (N : I → C) : Prop where
  weight (i) : 0 ≤ w i
  left (M) : (S.left M).RightExact
  right (X) : (S.right X).RightExact
  scale (M X) [IsBundle X] : l (S M X) = l M * R.rk X
  norm (X) [IsBundle X] : p X = R.rk X
  peak : ∃ K, IsCompact K ∧ IsPeak K p ∧ ∀ M, 0 < l M → (fun X => l (S M X) / l M) ∈ K
  limit (X) : Tendsto (fun i => w i * l (S (N i) X)) U (𝓝 (p X))

namespace PeakAction

variable {U : Ultrafilter I} {w : I → ℝ} {S : ActionA C R.C}
    {l : Length C ℝ} {p : R.C → ℝ} {N : I → C}
variable (h : PeakAction U w S l p N)
variable {A B D : I → C} {a b d : ℝ}

/-- Having limit row equal to `p` times limiting length. -/
structure Balanced (_ : PeakAction U w S l p N) (B : I → C) (b : ℝ) : Prop where
  size : Tendsto (fun i => w i * l (B i)) U (𝓝 b)
  tests (X) : Tendsto (fun i => w i * l (S (B i) X)) U (𝓝 (b * p X))

include h in
private theorem weighted {K} (hp : p ∈ K)
    (hk : ∀ M, 0 < l M → (fun X => l (S M X) / l M) ∈ K) (i : I) (M : C) :
    IsWeighted K (w i * l M) (fun X => w i * l (S M X)) := by
  refine ⟨mul_nonneg (h.weight i) (l.nonneg M), ?_⟩
  rcases (l.nonneg M).eq_or_lt with z | t
  · have r : IsProbe (fun X => l (S M X)) (l M) :=
      ⟨isReading l (h.left M), h.scale M⟩
    refine ⟨p,hp,fun X => ?_⟩
    have := r.vanish z.symm X
    dsimp only
    rw [this, ← z, mul_zero, zero_mul]
  · exact ⟨_,hk M t,fun X => by rw [mul_assoc, mul_div_cancel₀ _ t.ne']⟩

variable {h}
variable {f : ∀ i, Mor (A i) (B i)} {g : ∀ i, Mor (B i) (D i)}

theorem Balanced.split (hb : h.Balanced B b) (e : ∀ i, ShortExactA (f i) (g i))
    (hd : Tendsto (fun i => w i * l (D i)) U (𝓝 d)) :
    h.Balanced A (b - d) ∧ h.Balanced D d := by
  have ha : Tendsto (fun i => w i * l (A i)) U (𝓝 (b - d)) := by
    simpa only [l.add (e _), mul_add, add_sub_cancel_right] using hb.size.sub hd
  obtain ⟨K,k,hp,q⟩ := h.peak
  obtain ⟨s,t⟩ := hp.split k ha hd (fun i => h.weighted hp.mem q i (A i))
    (fun i => h.weighted hp.mem q i (D i))
    (fun X => by rw [sub_add_cancel]; exact hb.tests X)
    (fun i X => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((isReading l (h.right X)).short_le (e i)) (h.weight i))
  exact ⟨⟨ha,s⟩,hd,t⟩

variable (h)

/-- The rows from acting by any bundle tend to the same peak. -/
theorem bundle (X : R.C) [IsBundle X] :
    h.Balanced (fun i => S (N i) X) (p X) where
  size := h.limit X
  tests Y := by
    have e (M) : l (S (S M X) Y) = l (S M Y) * R.rk X :=
      (l.iso ((S.assoc M X Y).trans (((S.left M).iso (tBraid X Y)).trans
        (S.assoc M Y X).symm))).trans (h.scale _ _)
    simp_rw [e, ← mul_assoc]
    rw [h.norm X, mul_comm]
    exact (h.limit Y).mul_const _

theorem balanced (X : R.C) :
    h.Balanced (fun i => S (N i) X) (p X) := by
  obtain ⟨Y,t,hy,ht⟩ := R.cover' X
  have : IsBundle Y := ⟨hy⟩
  let m i := (S.left (N i)).map t
  have e (i) : ShortExactA (m i).ker.incl (m i) :=
    ⟨(m i).ker.incl_monic, (m i).exact_ker, (h.left _).map_epic ht⟩
  exact ((h.bundle Y).split e (h.limit X)).2

include h in
theorem mul (X Y : R.C) : p (X ⊗ₒ Y) = p X * p Y := by
  apply tendsto_nhds_unique (h.limit _)
  simp_rw [← l.iso (S.assoc ..)]
  exact (h.balanced X).tests Y

variable {X Y : R.C}

include h in
theorem rank (t : Mor X Y) :
    Tendsto (fun i => w i * l.rk ((S.left (N i)).map t)) U (𝓝 (rkArrow p t)) := by
  simp_rw [l.rk_map_right (h.left _), mul_sub]
  exact (h.limit _).sub (h.limit _)

theorem ker (t : Mor X Y) :
    let m i := (S.left (N i)).map t
    h.Balanced (fun i => (m i).ker.obj) (nullity p t) ∧
      h.Balanced (fun i => (m i).range.obj) (rkArrow p t) :=
  (h.balanced X).split (fun _ => Mor.short_factor _) (h.rank t)

end PeakAction

end OAI.NumberTheory.Langlands.FundamentalCurve
