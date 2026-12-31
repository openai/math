module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.LagAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-! Turn a bounded trajectory into a netted, peeled activation. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Period Compression ArithmeticShtukas.Pulse Matrix Traj
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : Nat.Primes} {T : Traj p ι} {K : ℝ}

-- Same argument as CubeOps, with explicit radius.
lemma Period.Thick.net {Λ : Period ι} (h : Λ.Thick K) {R} (r : K ≤ R) : Λ.Net R := by
  obtain ⟨g,f,hg,_⟩ := h
  intro x
  obtain ⟨x,rfl⟩ := (lin g).surjective x
  let y : ι → ℝ := fun i => ⌊x i⌋
  obtain ⟨q,hq,e⟩ := Λ.mem_ml.mp ((mem_ml_proj ..).mp ((f y).mpr fun i => ⟨_,rfl⟩))
  refine ⟨q,hq,le_trans ?_ (hg.trans r)⟩
  change Λ.phys q = lin g y at e
  rw [e, dist_eq_norm_sub, ← map_sub, lin_apply]
  apply (linfty_opNorm_mulVec _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  exact abs_le.mpr ⟨(neg_nonpos_of_nonneg zero_le_one).trans (Int.fract_nonneg (x i)),
    (Int.fract_lt_one (x i)).le⟩

lemma Traj.Bounded.netting (h : T.Bounded K) : Netting T.Λ T.M (100*K) := by
  obtain ⟨t,ht,g,b,hb,_,h⟩ := h
  exact ⟨g,b,t,ht,hb,h.net (le_mul_of_one_le_left h.nonneg (by norm_num))⟩

open EN ArithmeticIntersections.Meters

variable {k : LabelKit} {R : RateAtlas k} {G : Geo k} {Q : Choir R G p}
    {M : Lab finiteKit} {z : Msg ι Unit M} {m : Micro}

@[expose]
def Kindles (Q : Choir R G p) (w : PosReal) (m : Micro) (K : ℝ) (z : Msg ι Unit M)
    (T : Traj p ι) (x : ℝ → State (G.pull (R w)) M) : Prop :=
  Netting T.Λ T.M (100*K) →
  ∀ {t}, 0 ≤ t → ∀ u : Env p ι, u.Λ = T.Λ → Fr.Bounds u.g u.b T.M t →
    cost z u.dest t (u.point (Q.model w) T.M t) ≤ m.soot * t * w →
    dist (x t) (played (Q.model w) z T.Λ T.M t)
      ≤ leeway ι M m.smoke m.soot * t * √w

theorem Kindles.glow [ShellAPI] [SpliceAPI] {w : PosReal} {x}
    (hx : Kindles Q w m K z T x)
    (hq : Q.Valid) (hf : Resonant m) (hz : RipeAt m K z)
    (hT : StepOn T.M (Digit.slit p))
    {Y} (e : T.Fully Y 1) (hy : Y.Sane) (hb : Y.Bounded K)
    {δ} (hδ : leeway ι M m.smoke m.soot + 5*m.soot ≤ δ)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (x t) ((Q.sing m z Y).point t w) ≤ δ * √w * t := by
  have : Y.See T 1 1 := by simpa using e.symm 1
  have hb' := this.bounded_one zero_lt_one hT hb
  obtain ⟨u, hu⟩ : ∃ u : Env p ι, u.Bounds T t := by
    obtain ⟨i,h⟩ := (Fr.eventually_bounds 1 hT t).exists
    exact ⟨⟨T.Λ, _, _⟩, rfl, h⟩
  have shell := hf.shell (hq.player w) hz
  have h := hx hb'.netting ht u hu.eq hu.bounds (shell.played_cost hb' ht hu)
  rw [((hq.player w).moves hz.valid).see_eq hT hy.step ht (e t)] at h
  refine (dist_triangle_right _ _ _).trans ((add_le_add h ((hq.inTune hf hz hy hb).error w ht)).trans ?_)
  rw [← add_mul, ← add_mul, mul_right_comm]
  gcongr

end OAI.NumberTheory.Langlands.LatticeModifications
