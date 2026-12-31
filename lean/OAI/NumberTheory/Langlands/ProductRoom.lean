module

public import OAI.NumberTheory.Langlands.BTProduct
public import OAI.NumberTheory.Langlands.RankedScoreGrid
public import Mathlib.MeasureTheory.Group.Convolution
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.Probability.Langlands.CallConvolution
import OAI.NumberTheory.Langlands.BT.Product.ProductReader
import OAI.NumberTheory.Langlands.RectReads

/-!
# Mixed rectangle tools

Evenness from displacement convolution; gap criterion with linearity
for integration.

`BT.Product.room`: RectReader API with flexible target origin;
specialization and product readouts. Also single-score automatic grid
carriage.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands


open MeasureTheory


variable {L : Type*} [CompleteLattice L] [Ranked L]

namespace BT.Product

open Geometry.Langlands Probability.Langlands

variable {X : Type*} {Y : Type*} {Z : Type*}
  [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]
variable (P : BT.Product X Y Z) (x : X) {y : Y} (Q : Prism L y)

/-- Gap criterion for evenness; linear in active and output rank functions. -/
theorem even_iff :
    P.Even x Q ↔ ∀ (w : PosReal) (b : L) (u : X), x ≤ u → u ≤ shift x w →
      gap (P.mul x (Q.rect w b).val.val) (P.mul u y) = (rk (shift x w) - rk u) * rk b := by
  have criterion (w : PosReal) (b : L) (u : BTWin x w) :
      (gap (P.mul x (Q.rect w b).val.val) (P.mul u.val.val y) =
        (rk (shift x w) - rk u.val.val) * rk b) ↔
      rk (P.left y u ⊓ P.right x (Q.rect w b)) = rk u * rk b := by
    let a := P.left y u
    let c := P.right x (Q.rect w b)
    have hg : gap (P.mul x (Q.rect w b).val.val) (P.mul u.val.val y) =
        w * (rk c - rk (a ⊓ c)) := by
      rw [gap, mul_sub, BTWin.len_eq, BTWin.len_eq, sub_sub_sub_cancel_right,inf_comm]
      rfl
    have hu : rk (shift x w) - rk u.val.val = w * (BT.mass X - rk u) := by
      rw [mul_sub, BTWin.len_eq, rk_shift]; ring
    have hc : rk c = BT.mass X * rk b := by unfold c; rw [P.rk_right,Q.rk_rect]
    rw [hg, hu, hc, mul_assoc (w : ℝ), mul_right_inj' w.property.ne', sub_mul,
      sub_right_inj]
  exact ⟨fun h w b u hu hu' ↦ (criterion w b ⟨⟨u,hu,hu'⟩⟩).mpr (h ..),
    fun h w u b ↦ (criterion w b u).mp (h _ _ _ u.val.lower u.val.upper)⟩


/-- Displacement convolution (reservation: aggregate arithmetic
typically only has this evaluation by evaluation). -/
def Convolves : Prop :=
  ∀ x x' y y', displacement (P.mul x y) (P.mul x' y') =
    displacement x x' ∗ displacement y y'

variable {P}

/-- Gap between products from integrating active gap against passive
displacements. -/
theorem Convolves.gap_mul (h : P.Convolves) (x x' : X) (y y' : Y) :
    gap (P.mul x y) (P.mul x' y') =
      ∫ t, gap (shift x t) x' ∂(displacement y' y) := by
  have eq := callPayoff_displacement (P.mul x' y') (P.mul x y) 0
  rw [h, callPayoff_conv (integrable_displacement ..) (integrable_displacement ..),
    shift_zero] at eq
  simp_rw [callPayoff_displacement, zero_sub, ← gap_shift_left] at eq
  exact eq.symm

theorem Convolves.swap (h : P.Convolves) : P.swap.Convolves := by
  intro _ _ _ _
  exact (h ..).trans (Measure.conv_comm ..)

theorem Convolves.even (h : P.Convolves) : P.Even x Q := by
  apply (P.even_iff ..).mpr
  intro w b u hu hu'
  let q := (Q.rect w b).val.val
  let μ := displacement u x
  have nonpos : ∀ᵐ t ∂μ, t ≤ 0 :=
    (ae_displacement_le ..).mpr (by rw [shift_zero]; exact hu)
  have lower : ∀ᵐ t ∂μ, -(w:ℝ) ≤ t :=
    (le_ae_displacement ..).mpr (by rw [shift_le_iff,neg_neg]; exact hu')
  calc
    _ = ∫ t, gap (shift q t) y ∂μ := h.swap.gap_mul q y x u
    _ = ∫ t, (w+t) * rk b ∂μ := ?_
    _ = _ := by
      have hi : Integrable (fun a => a) μ := integrable_displacement ..
      rw [integral_mul_const, integral_add (integrable_const _) hi, integral_const,
        displacement_univ, integral_displacement, smul_eq_mul, rk_shift]
      ring
  apply integral_congr_ae
  filter_upwards [lower,nonpos] with t ht ht'
  dsimp only [q]
  rw [gap_shift_left, ← Q.strip_zero, gap_eq, Q.sup_strip_left (neg_nonneg.mpr ht'),
    Q.rk_strip (by linarith)]
  ring

variable (P) {x Q} {z : Z} {w : PosReal}

def wall (hz : P.mul x y = z) (u : BTWin x w) : BTWin z w :=
  let t := P.left y u
  ⟨⟨t.val.val, by rw [← hz]; exact t.val.lower, by rw [← hz]; exact t.val.upper⟩⟩

def screen (hz : P.mul x y = z) (v : BTWin y w) : BTWin z w := P.swap.wall hz v

lemma wall_pref (hz : P.mul x y = z) (t : ℝ) :
    P.wall hz (BTWin.pref x w t) = BTWin.pref z w t := by
  apply BTWin.ext
  change P.mul (BTWin.clip _ _ _).val.val y = (BTWin.clip _ _ _).val.val
  simp [P.sup_mul, P.inf_mul, P.shift_mul, hz]

variable [RankCC X] [RankCC Y] [RankCC Z]
variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω L}

/-- Room reader at an explicitly given product origin. -/
def room (hz : P.mul x y = z) (he : P.Even x Q) (hg : Q.Carries G)
    (w : PosReal) : RectReader Ω (BTWin x w) (BTWin z w) where
  law := G.law
  finiteLaw := inferInstance
  left := P.wall hz
  right s := P.screen hz (Q.rect w (G.cut s))
  left_inf := by subst z; exact (P.reader he hg w).left_inf
  right_inter := by subst z; exact (P.reader he hg w).right_inter
  left_top := by subst z; exact (P.reader he hg w).left_top
  right_univ := by subst z; exact (P.reader he hg w).right_univ
  rk_inf := by subst z; exact (P.reader he hg w).rk_inf

/-- A pane above passive score. -/
def pane (hz : P.mul x y = z) (Q : Prism L y) (S : Score L)
    (f : ℝ → BTWin x w) : BTWin z w :=
  ⨆ t, P.wall hz (f t) ⊓ P.screen hz (Q.rect w (S.ge t))

lemma reads_pane (hz : P.mul x y = z) (he : P.Even x Q) (hg : Q.Carries G)
    {S : Score L} {s} (hs : G.Realizes S s)
    {f : ℝ → BTWin x w} (hf : Monotone f) :
    (P.room hz he hg w).Reads (fun t => f (s t)) (P.pane hz Q S f) := by
  have e : P.pane hz Q S f = ⨆ v, (P.room hz he hg w).rect (f v) {t | v ≤ s t} := by
    unfold pane
    simp_rw [← hs.cut_ge]
    rfl
  rw [e]
  exact RectReader.reads_slit _ hs.meas hs.mono hf


lemma reads_mul_room (hz : P.mul x y = z) (he : ∀ a, P.Even a Q)
    {S : Score L} {b} (hb : Q.Sends S b)
    (hg : Q.Carries G) {s} (hs : G.Realizes S s)
    (hi : Integrable s G.law)
    (hmean : rk b - rk y = ∫ ω, s ω ∂G.law)
    (a : X) (w : PosReal) :
    (P.room hz (he x) hg w).Reads (fun ω => BTWin.clip x w (shift a (s ω)))
      (BTWin.clip z w (P.mul a b)) := by
  subst z
  exact P.reads_mul he hb hg hs hi hmean x a w

variable {A : Type*} [CompleteLattice A] [Ranked A] [CutOK A]
  {C : Type*} [CompleteLattice C] [Ranked C] [CutOK C]
  {I : IndepPair A L C} {H : Prism A x} {D : Prism C z}
variable {P}

variable [CutOK L]
lemma Compatible.room_reads (h : P.Compatible I H Q D) (hg : Q.Carries G)
    {f : Ω → A} {c : C} (hf : (I.reader G).Reads f c) (w : PosReal) :
    (P.room h.origin h.even hg w).Reads (fun ω => H.rect w (f ω)) (D.rect w c) := by
  have hz := h.origin
  subst z
  have t := h.spec hg hf w
  rw [BTWin.clip_val_val] at t
  exact t

end BT.Product

variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] {y : Y}

lemma Prism.carries_linear (Q : Prism L y)
    {Ω : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    (G : Grid Ω L) : Q.Carries G where
  inter w {s t} hs ht := by
    rcases hs.upper.total ht.upper with e|e
    · rw [Set.inter_eq_left.mpr e, inf_eq_left.mpr (Q.rect_mono _ (G.cut_mono hs ht e))]
    rw [Set.inter_eq_right.mpr e, inf_eq_right.mpr (Q.rect_mono _ (G.cut_mono ht hs e))]

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.RectReader.Reads

open MeasureTheory

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
  {Θ : Type*} [Preorder Θ] [MeasurableSpace Θ]
  {A : Type*} [CompleteLattice A] [Ranked A]
  {C : Type*} [CompleteLattice C] [Ranked C]

lemma expand_events {R : RectReader Ω A C} {R' : RectReader Θ A C} {p : Θ → Ω}
    {f : Ω → A} {c : C} (h : R.Reads f c)
    (hp : MeasurePreserving p R'.law R.law) (hm : Monotone p)
    (e : ∀ a {s}, UpperEvent s → R'.rect a (p ⁻¹' s) = R.rect a s) :
    R'.Reads (fun t => f (p t)) c := by
  obtain ⟨x,s,hs,hr, rfl⟩ := h
  exact ⟨x, fun i => p ⁻¹' s i, fun i => (hs i).preimage hp.measurable hm,
    hp.quasiMeasurePreserving.ae hr, iSup_congr fun i => (e _ (hs i)).symm⟩

lemma expand_grid {B : Type*} [CompleteLattice B] [Ranked B] [CutOK B]
    {I : IndepPair A B C} {S : Score B} {f : ℝ → A} {c : C}
    (h : (I.reader S.grid).Reads f c)
    {G : Grid Ω B} {s} (hs : G.Realizes S s) :
    (I.reader G).Reads (fun t => f (s t)) c := by
  rw [hs.grid] at h
  exact h.expand_events ⟨hs.meas,rfl⟩ hs.mono fun a t ht => by
    change I.rect a _ = I.rect a _
    rw [G.cut_map _ _ _ ht]

end OAI.NumberTheory.Langlands.RectReader.Reads
