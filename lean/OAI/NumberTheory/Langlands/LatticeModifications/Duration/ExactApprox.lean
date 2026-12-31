module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Exact
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Backstage
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Balance

import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Accuracy
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank

/-!
# Exact profile approximation via reductions of generic subspaces

Same comparison as `Duration.Balance`, here comparing one actual prefix
to the prefix from the generic cut (which is exactly flat).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open CategoryTheory.Langlands

section

open FB BL

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  [LengthComplete C] [GenericKit.{0}]
variable {A : Row (FB C)} {W M lo hi : ℝ}

private lemma exact_near (hw : 0 < W)
    {z : system C A} {U : Sb (gen C A.obj)}
    (hz : Covers (2*W) z U lo hi)
    (mass : A.dim⁻¹ * rk U = M) (mp : 0 < M)
    (a : ℝ) {δ : ℝ} (hd : 0 ≤ δ) (gain : a ≤ lo) (cut : a ≤ M) (cost : hi ≤ a + δ) :
    ExactNear 0 z W M δ := by
  let x := shift (cash A (genRed (2*W) U)) (-(2*W))
  have pos : 0 ≤ 2*W := by positivity
  have chip (h) (hle : h ≤ 2*W) : packet 0 x h = cash A (genTail (2*W) h U) := by
    unfold x
    rw [packet, genTail, cash_tau A pos _ (sub_nonneg.mpr hle),
      shift_shift, show -(2*W)+h = -(2*W-h) by ring]
  have len (h) (hle : h ≤ 2*W) : gap (packet 0 x h) 0 = M * max h 0 := by
    rw [chip h hle, gap_cash, rk_genTail_of_le hle, mul_comm _ (rk _), ← mul_assoc, mass]
  refine ⟨x, accurate mp le_rfl hw ?_, ?_⟩
  · intro w hp hle
    rw [len w hle, max_eq_left hp.le]
    simp
  intro h hp hW
  have hle : h ≤ 2*W := by linarith
  obtain ⟨-,al,y,g,k,b,c⟩ := hz
  have bound : packet 0 x h ≤ packet 0 y h :=
    (chip h hle).trans_le (g.tail pos hle)
  obtain ⟨_,t,t'⟩ := entry hd hp.le le_rfl hle k b (gain.trans al)
    (c.trans cost) (show 0 ≤ packet 0 x h from le_sup_right) bound
    (by rw [len h hle]; exact mul_le_mul_of_nonneg_right cut (le_max_right ..))
  exact ⟨by rw [len h hle,max_eq_left hp.le], t.gap_le t'.upper, t'.gap_le t.upper⟩

end

open EN ArithmeticIntersections Arith Filter _root_.Topology

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [Coherent B.R] {f : Festival B T R} {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  {r : Station I l y} {A : Badges} {U : UFrame I}
  {W : I → ℝ} {d : I → Badge → ℝ}

variable [GenericKit.{0}] [SlopeTensor B.R] [(B.prime p).Central]
  [f.lift.Sound] [BT.AptAPI.{0}] [VelocityKit.{0}] [NeutralTensor B.R] [Complete B.R]

public lemma exactSeats (hr : r.Valid U A)
    (hw : ∀ᶠ i in U.f, 0 < W i) (flex : Flexible r A U W d)
    (hd : f.Ready p)
    (play : PressureRoots.TautPlayback f r A U.f)
    (conv : ∀ e : EncoreSeat (B.prime p), (FB.system e.C).Convolution) :
    ExactSeats f r A U.f W d := by
  intro n ε he
  have below : 1 - ε/2 < 1 := by linarith
  have above : 1 < 1 + ε/2 := by linarith
  have wide := flex.double_width
  filter_upwards [hw, flex.positive, eventual_margin _ _ hr, play n 64, wide.ample,
    (bid_low _ _ hr).eventually (le_mem_nhds below),
    (bid_high _ _ hr wide).eventually (ge_mem_nhds above),
    (hr.lot ⊤).eventually (le_mem_nhds below)]
    with i hw pos margin plays ht lo hi lot X hX
  intro z L Q
  have qm : 0 < Q := quota_pos ..
  have hn := (mul_pos he qm).le
  have cut : (1-ε/2)*Q ≤ L := (le_div_iff₀ qm).mp lot
  refine ⟨?_, fun e => ?_⟩
  · have le : L ≤ Q := r.lot_le ..
    rw [abs_le]; constructor <;> linarith only [cut, le, hn]
  have hx := plays X hX
  have hl : r.Loud (vox f e) ⊤ A i X := fun j => (hx j).2 e.s.e
  have hp := pays_rectangle f e r A (conv e) hd d i X
    (by positivity : 0 < 2*W i) (W := fun j => 2*W j) le_rfl ht hl
    (fun j => ⟨(hx j).1 _ (pos j.1 j.1.2).le, margin j⟩)
  refine exact_near hw hp.2 ?_ (r.lot_pos ..) _ hn ((le_div_iff₀ qm).mp lo) cut ?_
  · let row := singRow f e (r.lab R ⊤ A i)
    have dim : row.dim = 1 := (e.s.rows.row_dim _).trans (f.lift.dim ..)
    rw [dim, inv_one, one_mul]
    exact Station.rk_cut _ _ _ _ (hd.member _ e.actual).toValid.rankLaw _ hl
  · refine ((div_le_iff₀ qm).mp hi).trans_eq ?_
    ring

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
