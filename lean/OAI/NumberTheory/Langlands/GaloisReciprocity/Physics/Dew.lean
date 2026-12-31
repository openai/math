module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Basin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.GasJoin
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.SplitOff.ProfileSplit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.Probability.Langlands.Cov.Dual
import OAI.Probability.Langlands.CovarianceDiagonalization
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Ask
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bell
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Projection

/-!
# Plain price in a scalar dip

Relate quotes (atomic prices) to full bath increments, via the auxiliary
axis split, and direct slope calibration on marker-free wires.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Probability.Langlands

open Noise Pitch EN Cov _root_.Filter Fwd
open scoped Topology

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I ι : Type} [Fintype υ] [Fintype ι] [DecidableEq ι]

namespace Date

variable (d : Date s υ)

def drop (j : ℕ) (b : Ori) (t : ℝ) : State d.C.G (WordLab d.W) :=
  d.pal.scalar d.C.G j (season b t)

def dew (j : ℕ) (b : Ori) (t : ℝ) : ℝ :=
  plain d.W d.C b (d.drop j b t)

namespace Valid

variable {d} (h : d.Valid)
include h

theorem split {A B : Alphabet} {x : State d.C.G A} {y : State d.C.G B} {p : Port A B}
    (hs : SplitOff p x y) (z : d.pane → d.S.Flag (d.A.prod A)) :
    pairing (d.T.base (gas d.W d.C y))
        (d.T.draw (fun j => d.S.run (plug d.A p) (z j))) =
      pairing (d.T.base (gas d.W d.C x)) (d.T.draw z) := by
  rw [← h.sound.route_draw (fun _ => plug d.A p), h.sound.route_const,
    Score2.pairing_eq, Score2.pairing_eq]
  exact h.ready.climate.pair_adjoin_gas_split d.W _ _ hs _

theorem quote_zero (j : ℕ) (b : Ori) (t : ℝ) : d.quote j b (fun _ => 0) t = 0 := by
  change ask d.C d.p b d.T (d.drop j b t) _ = _
  simp [ask_eq _ _ _ _ h.sound, h.ready.climate.price_zero]


omit h in
private theorem diag_axis (b : Ori) (i : ι) (t : ℝ) :
    temper b (exp (t • Herm.square (axis i))) =
      diag (fun j => if j = i then season b t else 0) := by
  have he : season b t • Herm.square (axis i) =
      Herm.diag (fun j => if j = i then season b t else 0) := by
    ext a c : 2
    by_cases ha : a = i <;> by_cases hc : c = i <;> subst_vars <;>
      simp_all [Herm.val_diag, Matrix.diagonal_apply, axis, Matrix.vecMulVec_apply, eq_comm]
  rw [← exp_diag, ← he]
  cases b <;> simp [temper, season]

theorem quote_axis [Thermal] (l : ι → ℕ) (i : ι) (b : Ori) (r : d.pane → d.Row) (t : ℝ) :
    d.quote (l i) b r t =
      - pairing (d.seat l (temper b (exp (t • Herm.square (axis i)))))
        (d.T.draw (fun j => d.read b (r j) (.bare i))) + d.dew (l i) b t := by
  rw [diag_axis]
  have hs := SplitOff.profile_axis (exact_palette s d.k d.D) h.ready.noise l
    (fun j => if j = i then season b t else 0) i
  simp only [↓reduceIte] at hs
  have hp := h.split (hs.trans (SplitOff.left _ (d.pal.profile _ l 1)))
    (fun j => pivot d.C d.p b (r j))
  rw [quote,h.rank,one_mul, Stage.cost, ← Score2.pairing_eq]
  exact congrArg (fun x => -x + d.dew (l i) b t) hp.symm

theorem dew_warm (j : ℕ) (b : Ori) (t r : ℝ) :
    plain d.W d.C b (warm (d.drop j b t) (season b t - season b r)) =
      d.dew j b t + (t - r) := by
  have := h.ready.W_nontrivial
  rw [dew]
  cases b
  · exact h.ready.climate.plain_low_warm ..
  · rw [h.ready.climate.plain_high_warm]
    unfold season
    ring

end Date.Valid

namespace Calendar

variable (c : Calendar s υ I) [hc : Fact c.Valid] [Thermal]

theorem dew_diff (j : ℕ) (b : Ori) (t r : ℝ) :
    Tendsto (fun a => (c.d a).dew j b t - (c.d a).dew j b r) c.u (𝓝 (r-t)) := by
  have z := c.flood.tendsto_loss.mul_const |season b t - season b r|
  rw [zero_mul] at z
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ z
  filter_upwards [hc.out.eventually, c.flood.good 0, c.flood.level j,
    c.flood.window (season b t), c.flood.window (season b r)] with a ha hg hj ht hr
  have := ha.ready.W_nontrivial
  have hd := hg.scalar_warm ha.ready.noise hj ht hr
  rw [Real.dist_eq, show ∀ x y : ℝ, x - y - (r-t) = x + (t-r) - y from fun _ _ => by ring,
    ← ha.dew_warm, Date.dew]

  refine le_trans (abs_plain_sub_le b ha.ready.climate _ _) ?_
  rw [ha.ready.climate.dist_gas]
  refine le_trans (mul_le_mul_of_nonneg_left hd (temp_nonneg _)) ?_
  rw [← mul_assoc, ha.ready.temp_mul_speed, one_mul]

variable {c} {l : ι → ℕ} {b : Ori} {i : ι} {r : c.Row}

theorem Rep.quote_diff {ξ : Tits (c.Space l)} (h : c.Rep (c.reading b r (.bare i)) ξ) (t : ℝ) :
    Tendsto (fun a => c.quote (l i) b r a t - c.quote (l i) b r a 0) c.u
      (𝓝 (ξ.busemann 0 ((c.basin l b).pt (exp (t • Herm.square (axis i)))) - t)) := by
  have hb := (h.busemann_soak (temper b (exp ((0 : ℝ) • Herm.square (axis i))))
    (temper b (exp (t • Herm.square (axis i))))).add (c.dew_diff (l i) b t 0)
  nth_rw 2 [show temper b (exp ((0 : ℝ) • Herm.square (axis i))) = 1 by simp [temper_one]] at hb
  rw [soak_one, zero_sub, ← sub_eq_add_neg] at hb
  refine hb.congr' ?_
  filter_upwards [hc.out.eventually] with a ha
  unfold quote reading
  rw [ha.quote_axis l i, ha.quote_axis l i]
  ring

theorem Rep.clear_axis {ξ : Tits (c.Space l)}
    (h : c.Rep (c.reading b (fun _ => 0) (.bare i)) ξ) (t : ℝ) :
    ξ.busemann 0 ((c.basin l b).pt (exp (t • Herm.square (axis i)))) = t := by
  rw [← sub_eq_zero]
  refine tendsto_nhds_unique (h.quote_diff t) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hc.out.eventually] with a ha
  simp [quote, ha.quote_zero]

theorem Rep.stamp {V : Type} [AddCommGroup V] [Module ℂ V]
    {g : Response.Graph (c.basin l b) V} {v : V}
    (h : c.Rep (c.reading b r (.bare i)) (g.line v (axis i))) :
    g.TraceGoal v (axis i) ↔ c.Cap (l i) b r := by
  have lim (t s : ℝ) :
      Tendsto (fun a => c.quote (l i) b r a t - c.quote (l i) b r a s)
        c.u (𝓝 (g.response v (axis i) t - g.response v (axis i) s)) :=
    ((h.quote_diff t).sub (h.quote_diff s)).congr fun _ => by ring
  constructor
  · intro H t s ht hs ε he
    exact (lim t s).eventually (ge_mem_nhds (lt_add_of_le_of_pos (H ht hs) he))
  · intro H t s ht hs
    exact le_of_forall_pos_le_add fun ε he =>
      le_of_tendsto (lim t s) (H t s ht hs ε he)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
