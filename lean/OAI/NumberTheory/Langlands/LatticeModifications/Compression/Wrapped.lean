module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ChangeLetter
import OAI.NumberTheory.Langlands.FinLaw.Uniform
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Grids
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.OK
public import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FloorCarry
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.FinLaw.Integer
import OAI.NumberTheory.Langlands.FinLaw.EntropyPi

/-!
# Cost of a wrapped change

A shift that only occurs at wraps around box sides has small cost relative
to the unwrapped variation. Here is an entropy rule based on
an exact cancellation of first moments. For example, if we have
positions in a box and change positions via cyclic addition by a
fixed vector, bijectively, the entropy of the correction (by box widths)
is controlled by the size of that vector. It needn't even be fixed, as
long as it's invariant under that change.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab Canvas
open FinLaw (unif)

variable {ι : Type} {Ω : Type*}

/-- A wrap correction r is the sum of a (small in mean)
delta and a change in positions under a permutation. -/
def Wrapped [Finite Ω] [Nonempty Ω] (b : V ι) (r : Ω → V ι) (h : ℝ) : Prop :=
  Vpos b ∧ (∀ a, r a ∈ net b) ∧
    ∃ (δ x : Ω → V ι) (e : Ω ≃ Ω),
      (∀ a, inside b (x a)) ∧
      (∀ a, r a=δ a + x a - x (e a)) ∧ (∀ a, δ (e a)=δ a) ∧
      (∀ i, (unif Ω).expect (fun a => |δ a i|) ≤ h * b i)

namespace Wrapped

variable [Finite Ω] [Nonempty Ω] {b : V ι} {r : Ω → V ι} {h : ℝ}
  (hw : Wrapped b r h)
include hw

lemma mean (i : ι) : (unif Ω).expect (fun a => |r a i|) ≤ h * b i := by
  obtain ⟨hb, hr, δ, x, e, hx, eq, inv, hd⟩ := hw
  let f a := if 0 ≤ δ a i then x a i else -(x a i)
  have m a : |r a i| = |δ a i| + (f a - f (e a)) := by
    have hv := congrFun (eq a) i
    rw [Pi.sub_apply, Pi.add_apply] at hv
    unfold f
    rw [inv]
    split_ifs with g
    · have hp := tick_nonneg (hb i) (hr a i) (by linarith [(hx a i).1, (hx (e a) i).2])
      rw [abs_of_nonneg hp, abs_of_nonneg g, hv]
      ring
    · have hn := tick_nonneg (hb i) (neg_mem (hr a i)) (by linarith [(hx a i).2, (hx (e a) i).1])
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), hv]
      ring
  simp_rw [m, FinLaw.expect_add, FinLaw.expect_sub, expect_equiv, sub_self, add_zero]
  exact hd _


lemma entropy [Fintype ι] :
    (unif Ω).entropy r ≤ Nat.card ι * (9 * h ^ (2 / 3:ℝ)) := by
  choose X eq using fun i a => mem_ticks.mp (hw.2.1 a i)
  let P := unif Ω
  have hi i : P.expect (fun a => |(X i a:ℝ)|) ≤ h := by
    apply le_of_mul_le_mul_right _ (hw.1 i)
    refine le_trans ?_ (hw.mean i)
    rw [mul_comm, ←FinLaw.expect_const_mul]
    refine P.expect_mono (fun a _ => ?_)
    rw [eq, abs_mul, abs_of_pos (hw.1 i), mul_comm]
  refine le_trans (ent_le P (y:=fun a i => X i a) ?_) ((P.entropy_joint_le X).trans
    ((Finset.sum_le_sum (fun i _ => P.entropy_int_le_pow _ (hi i))).trans (by
      simp [Nat.card_eq_fintype_card])))
  intro a c he
  ext i
  rw [eq, eq, congrFun he i]

lemma sqrt_entropy [Fintype ι] (hp : 0 ≤ h) :
    √((unif Ω).entropy r) ≤ 3 * dimCost ι * h ^ (1 / 3:ℝ) := by
  unfold dimCost
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, hw.entropy.trans ?_⟩
  rw [mul_pow, ←Real.rpow_mul_natCast hp, mul_pow]
  norm_num
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

end Wrapped

variable [Fintype ι] [ReadingComparisonResults]
  {A B : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
  {T w h : ℝ} {b : V ι} (g : Good H w)
include g

omit [Fintype ι] in
lemma Good.close_shift {s : Shift A D}
    (ht : 0 ≤ T) {x : State H A} (low : LowAll x 0) (hi : High s x T)
    {y : State H B} (low' : LowAll y 0)
    (d : B → D) (m : Ω → B) {n n' : Ω → A} (he : ∀ i, s (n i) (d (m i)) = n' i) :
    Close (4 * √((unif B).entropy d) * T * √w)
      (tile n x * tile m y) (tile n' x * tile m y) := by
  let := g.control
  let e := (s.onFst B).byMap ⟨fun a => d a.2, trivial⟩ (fun _ _ => rfl)
  have h₁ := g.change ht (low.tens low') (hi.onFst _) e (fun a => d a.2) (fun _ => rfl)
  erw [←FinLaw.entropy_map _ Prod.snd, FinLaw.map_unif_snd] at h₁
  rw [tile_mul, tile_mul]
  refine ⟨_, _, _, _, ?_, rfl, h₁⟩
  exact tile_eq_tile.mpr ⟨e, fun i => Prod.ext (he i) rfl, rfl⟩

lemma Wrapped.close_shift {r : B → V ι} (hw : Wrapped b r h)
    (hp : 0 ≤ h) (ht : 0 ≤ T)
    {x : State H D.lab} (cap : Caps D x 0 T)
    {y : State H B} (low : LowAll y 0)
    (q : V ι → D) (m : Ω → B) {n n' : Ω → D} (he : ∀ i, n i + q (r (m i)) = n' i) :
    Close (12 * dimCost ι * h ^ (1 / 3:ℝ) * T * √w)
      (tile n x * tile m y) (tile n' x * tile m y) := by
  let := g.control
  refine (g.close_shift ht cap.lowAll cap.high low (q ∘ r) m he).mono ?_
  have le : √((unif B).entropy (q ∘ r)) ≤ 3 * dimCost ι * h ^ (1 / 3:ℝ) :=
    (Real.sqrt_le_sqrt (ent_le _ (fun _ _ => congrArg q))).trans (hw.sqrt_entropy hp)
  rw [show 12 * dimCost ι * h ^ (1 / 3:ℝ) = 4 * (3 * dimCost ι * h ^ (1 / 3:ℝ)) by ring]
  gcongr

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
