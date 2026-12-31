module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Covar

/-!
Coarse regular grades are ready to branch.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {M : ModeAlg} {ι L : Type} [Fintype ι]
variable [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}

lemma recenter {p : L → Prop} {d : L → ℝ} {D : Degree L}
    (h : Fits p d D) (t : ℝ) :
    Fits p (fun x => d x - t * rk x) (D + Degree.flat (-t)) where
  bot := h.bot
  top := h.top
  value hx := by simp [h.value hx, sub_eq_add_neg]
  exact hx := h.exact (by intro e; apply hx; simp [e])

namespace Room

section
variable (r : Room M ι L) (G : FlagChain L n)

omit [Fintype ι] [CutOK L] in
lemma mass_mean (i) :
    G.mass i • r.mean G i = r.g (G.hi i) - r.g (G.lo i) := by
  by_cases h : G.mass i = 0
  · rw [h, eq_of_le_of_rk_ge (G.le i) (sub_nonpos.mp h.le), sub_self, zero_smul]
  exact smul_inv_smul₀ h _

omit [CutOK L] in
lemma eval_mean (i) (Y) :
    M.eval (r.mean G i) Y * G.mass i =
      r.d Y (G.hi i) - r.d Y (G.lo i) := by
  simpa [d, M.smul_eval, M.sub_eval, mul_comm] using
    congrArg (fun A => M.eval A Y) (r.mass_mean G i)

end

namespace Valid

variable {r : Room M ι L} (h : r.Valid)
variable {G : FlagChain L n} (hg : r.regular G)
variable {Y : M.Sq ι}

include h

omit [CutOK L] in
lemma finite {x} (hx : r.reg x) : r.h x ≠ ⊥ := by simp [h.agree _ hx]

omit [CutOK L] in
lemma D_one : 1 ≤ r.D := M.one_le.trans h.D_ge

include hg

omit [CutOK L] in
lemma herm_mean (i) : (r.mean G i).IsHermitian :=
  ((h.herm _ (hg _)).sub (h.herm _ (hg _))).smul (by simp [IsSelfAdjoint])

omit [CutOK L] in
lemma bench_agree (i) {x} (hx : (r.bench G r.X i).reg x) :
    (r.bench G r.X i).h x = (r.bench G r.X i).v x := by
  simp [bench, h.agree _ hx, h.agree (G.lo i) (hg _)]

lemma horizontal (Y) (i) :
    GoodRaw (r.bench G Y i).finite (r.bench G Y i).h :=
  rawFits (recenter ((fitsRaw r.h).slice (G.le i)
    (h.finite (hg _)) (h.finite (hg _))) _)

lemma raw_X (i) : IsRaw (r.bench G r.X i).reg (r.bench G r.X i).v := by
  obtain ⟨B,hb⟩ := (h.horizontal hg r.X i).bounded
  refine ⟨hg _, hg _, by simp [bench], B, fun x hx => ?_⟩
  rw [← h.bench_agree hg i hx]
  exact hb x (h.finite hx)

lemma vert (hy : M.PD Y) (i) :
    ∃ D, Fits (r.bench G Y i).reg (r.bench G Y i).v D := by
  obtain ⟨D, e, g⟩ := h.closed Y hy
  have f : Fits r.reg (r.d Y) D :=
    ⟨⟨by simpa using hg 0, by simpa using hg (Fin.last _), e _⟩, g _⟩
  exact ⟨_, recenter (f.slice (G.le i) (hg _) (hg _)) _⟩

lemma ready (hy : M.PD Y) (hw : r.w G Y ≠ ∞) (i) : (r.bench G Y i).Ready where
  extends_cut hx := h.finite hx
  vertical := h.vert hg hy i
  centered := sub_eq_zero.mpr (r.eval_mean G i Y).symm
  live := ENNReal.sum_ne_top.mp hw i (Finset.mem_univ i)
  horizontal := h.horizontal hg Y i

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Room.Valid
