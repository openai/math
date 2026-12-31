module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Disc
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.LocalFlare

/-!
# Finite-duration windows: live arithmetic arrays in the library

Supplements Disc (duration reading). Enables seeing FD occupation directly:
each offer a window subobject; FD bid is their sum; agrees to vanishing error
with stationary-recipe bid. Even after intersecting each one with the library.
Through any flexible gauge; pulls preserve estimates via `Mor.gap_pull` as before.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open CategoryTheory.Langlands Combinatorics Combinatorics.Langlands

open Duration

section
open FB BL

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
variable (A : Row (FB C)) {w : ℝ}

lemma cash_dist (hw : 0 ≤ w) (dim : A.dim = 1) (x y : Sb (win w A.obj)) :
    gap (cash A x) (cash A y) = gap x y := by
  have h := gap_chain (cash A x) (cash A y) 0
  rw [sup_of_le_left (cash_base A hw y), ← cash_sup A hw, gap_cash, gap_cash, dim] at h
  rw [gap_eq x y]
  simpa using (eq_sub_of_add_eq h.symm)

lemma cash_inf (hw : 0 ≤ w) (dim : A.dim = 1) (x y : Sb (win w A.obj)) :
    cash A (x ⊓ y) = cash A x ⊓ cash A y := by
  have mono : Monotone (cash A (d := w)) := by
    intro a b h
    rwa [← gap_eq_zero, cash_dist A hw dim, gap_eq_zero]
  refine eq_of_le_of_rk_ge (le_inf (mono inf_le_left) (mono inf_le_right)) ?_
  have h : gap (cash A x) (cash A (x ⊓ y)) = gap (cash A x) (cash A y) := by
    rw [cash_dist A hw dim, cash_dist A hw dim, gap, gap, inf_eq_right.mpr inf_le_left]
  rw [gap, gap, inf_eq_right.mpr (mono inf_le_left)] at h
  exact (sub_right_inj.mp h).ge

lemma cash_inj (hw : 0 ≤ w) (dim : A.dim = 1) :
    Function.Injective (cash A (d := w)) := by
  intro x y h
  apply le_antisymm <;> apply gap_eq_zero.mp <;> rw [← cash_dist A hw dim, h, gap_self]

variable {v : ℝ}

/-- Cash identifies inclusion of a shorter segment: in present coordinates
its LMS lattice is unchanged (base 0 common, upper bound grows). -/
lemma cash_push_up (hw : 0 ≤ w) (h : w ≤ v) (S : Sb (win w A.obj)) :
    cash A ((up _ h).push S) = cash A S := by
  obtain ⟨T,rfl⟩ : ∃ T, (down A.obj h).push T = S := ⟨_,(epic_down _ _).push_pull S⟩
  rw [← Mor.seq_push, down_up, cash_tau A (hw.trans h) T (sub_nonneg.mpr h), cash, cash,
    ofSb_push_down hw, A.point_sup, shift_sup]
  rw [show (base A.obj).move (-w) = shift (base A.obj) (-w) from rfl, A.point_shift,
    A.point_base, shift_shift, shift_shift, neg_add_cancel, shift_zero]
  rw [show v + -(v-w) = w by ring]

lemma cash_pull_up (hw : 0 ≤ w) (dim : A.dim = 1)
    (h : w ≤ v) (S : Sb (win v A.obj)) :
    cash A ((up _ h).pull S) = cash A S ⊓ shift 0 w := by
  rw [← cash_push_up A hw h, Mor.push_pull, cash_inf A (hw.trans h) dim,
    ← Mor.push_top, cash_push_up A hw, cash, cash, ofSb_top, A.point_base]

variable [LengthComplete C]

lemma cash_packet {x : system C A} (hw : 0 ≤ w) (hx : x ≤ 0) :
    cash A (Function.invFun (cash A (d := w)) (packet 0 x w)) = packet 0 x w := by
  apply Function.invFun_eq
  let t := packet 0 x w
  have lo : 0 ≤ t := le_sup_right
  have hi : t ≤ shift 0 w := sup_le (shift_mono_left _ hx) (le_shift _ hw)
  have hb : IsScalarBound 0 t := ⟨w, (shift_le _ (neg_nonpos.mpr hw)).trans lo, hi⟩
  obtain ⟨y, hy⟩ := A.exists_point (hb.shift (-w))
  have yu : y ≤ base A.obj := by
    rw [← A.point_le_point, A.point_base, hy]
    exact le_shift_iff.mp hi
  have yl : shift (base A.obj) (-w) ≤ y := by
    rw [← A.point_le_point, A.point_shift, A.point_base, hy]
    exact shift_mono_left _ lo
  let L := baseLayer A.obj w
  refine ⟨L.sb yu, ?_⟩
  erw [cash, show ofSb (L.sb yu) = y from L.lift_sb yu (inf_le_right.trans yl), hy,
    shift_shift, neg_add_cancel, shift_zero]

end

open EN ArithmeticIntersections Arith Filter

variable [HaveSys] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] [SlopeTensor B.R] [NeutralTensor B.R]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} [(B.prime p).Central]
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
variable {U : UFrame I}
variable (f : Festival B T R) (c : Encore (B.prime p)) (r : Station I l y) (A : Badges)

abbrev coin (i) (e) {w : ℝ} :=
  cash (d := w) (singLab f r A (c.seat e) i)

def track (d) (i) (e) (w) (x : r.poses A i) :=
  packet 0 (read f (c.seat e) (rectangle f r A d i x)) w

def groove (d : I → Badge → ℝ) (i) (e) (w : ℝ) (x : r.poses A i) :
    Sb (win w ((folio f c r A).bundle i e)) :=
  Function.invFun (coin f c r A i e) (track f c r A d i e w x)

private lemma press {d H i x δ} (h : Stamped f r A d H i x δ) {w} (hw : 0 ≤ w)
    (wh : w ≤ H) (e) :
    coin f c r A i e (groove f c r A d i e w x) = track f c r A d i e w x ∧
    rdist (groove f c r A d i e w x) (genRed w ((folio f c r A).cut i e x)) ≤ δ * w := by
  obtain ⟨hx, h⟩ := h (c.seat e)
  have eq : coin f c r A i e (groove f c r A d i e w x) = track f c r A d i e w x :=
    cash_packet _ hw hx
  refine ⟨eq, ?_⟩
  specialize h hw le_rfl wh
  erw [genTail_self, max_eq_left hw] at h
  have move (X Y : Sb (win w ((folio f c r A).bundle i e))) :
      gap (coin f c r A i e X) (coin f c r A i e Y) = gap X Y :=
    cash_dist _ hw (singLab_dim f r A (c.seat e) i) X Y
  rw [rdist, ← move, ← move (genRed ..), eq]
  exact h

omit [HaveSys] [GenericKit] [VelocityKit] in
private lemma restrictDist {L : Type*} [Lattice L] [Ranked L] (x y w : L) :
    rdist (x ⊓ w) y ≤ rdist x y + gap y w := by
  rw [rdist, rdist, add_assoc]
  exact add_le_add (gap_mono_left inf_le_left _) (gap_inf₂_right ..)

variable [Complete B.R]

/-- Each packet in window; actual sum; quantitative FD bid agreement
(with or without intersecting each packet to restrict to the library). -/
theorem pressed (thin : Thin f r A U)
    {L} (packed : (folio f c r A).Packed U (loose r A) L)
    {t} (ht : SoundTicket r A U t) {a} (ha : a ∈ (folio f c r A).arrays U t)
    (g : Gauge U) {d} (flex : Flexible r A U g.w d)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ e,
      let w := g.w i
      let s := groove f c r A d i e w
      (∀ x ∈ a i, coin f c r A i e (s x) = track f c r A d i e w x) ∧
      coin f c r A i e ((a i).sup s) = live f c r A d a i e w ∧
      ∀ W, genRed w (L i e) ≤ W →
        rdist ((a i).sup fun x => s x ⊓ W) ((folio f c r A).bid a i e w) /
          (folio f c r A).scale g i ≤ ε := by
  let N := folio f c r A
  obtain ⟨n, k, ha⟩ := ha
  obtain ⟨m, hm⟩ := ht n
  let K' := max k 1
  have kp : 0 < K' := lt_max_of_lt_right zero_lt_one
  let δ := ε / 2 / K'
  have dp : 0 < δ := by positivity
  filter_upwards [ha, hm, thin (Eventually.of_forall g.pos) flex m _ dp, packed m _ dp]
    with i ha hm stamp tight e
  intro w s
  have hw : 0 ≤ w := (g.pos i).le
  have ok x hx := hm x (ha.1 x hx)
  have core x hx := press f c r A (stamp x (ok x hx)) hw le_rfl e
  refine ⟨fun x hx => (core x hx).1, ?_, ?_⟩
  · erw [live, read_offer, coin, cash_pile _ hw]
    exact le_antisymm (pile_mono _ fun x hx => (core x hx).1.le)
      (pile_mono _ fun x hx => (core x hx).1.ge)
  · intro W hW
    rw [div_le_iff₀ (N.scale_pos g i)]
    unfold Notebook.bid rdist
    refine (add_le_add (Langlands.gap_sup ..) (Langlands.gap_sup ..)).trans ?_
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _x ∈ a i, (δ * N.mass i * w + w * (δ * N.mass i)) := by
        refine Finset.sum_le_sum fun x hx => (restrictDist ..).trans ?_
        exact add_le_add (core x hx).2
          ((gap_anti_right hW _).trans ((PointJob.scaledGap _ _ hw).trans
            (mul_le_mul_of_nonneg_left (tight e x (ok x hx)) hw)))
      _ = w * (2 * δ) * ((a i).card * N.mass i) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ w * (2 * δ) * (K' * N.unit i) :=
        mul_le_mul_of_nonneg_left
          (ha.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (N.unit_pos i).le))
          (by positivity)
      _ = ε * (w * N.unit i) := by dsimp only [δ]; field_simp

omit [HaveSys] [GenericKit] [VelocityKit] in
lemma grows (g : Gauge U) {d} (flex : Flexible r A U g.w d)
    {α} (ha : 0 < α) :
    Flexible r A U (g.mul α ha).w d := by
  refine ⟨flex.positive, fun b => ?_⟩
  rw [← zero_mul α]
  refine ((flex.ratio b).mul_const α).congr' ?_
  exact Eventually.of_forall fun i => by dsimp only [Gauge.mul]; ring

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
