module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Redeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Tensor
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Rise of a leaf

Charge half a width against a small score change. The score-paid
bill from `Redeem` supplies a top-atom estimate at the changed
score; exact tail shift/clipping gives a lower estimate at depth.
Thus each leaf contributes relative rise at least half of
`min 1 (width/duration)`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open Geometry.Langlands
open EN ArithmeticIntersections Arith _root_.MeasureTheory Set

lemma face_cut {X : Type*} [Lattice X] [Ranked X] [BT X] {x y : X} {d}
    (h : x ≤ shift y d) (o : X) :
    face x o ≤ (displacement o y).real (Ici (-d)) := by
  apply le_trans (b := face (shift y d) o)
  · rw [face_eq, face_eq]
    exact sub_le_sub_left (profit_anti h o) _
  have law := displacement_shift_shift o y 0 d
  rw [shift_zero, sub_zero] at law
  have pre : (· + d) ⁻¹' Ici 0 = Ici (-d) := by
    ext; simp only [mem_preimage, mem_Ici]; constructor <;> intro hd <;> linarith
  rw [face, law, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici, pre]
  exact le_rfl

lemma clip_shift_prefix {X : Type*} [Lattice X] [Ranked X] [BT X]
    (o x : X) (b : ℝ) {r s d : ℝ} (hd : 0 ≤ d) (hr : r ≤ s+d) :
    clip o (shift x r) b ≤ shift (clip o (shift x s) b) d := by
  rw [clip, clip, shift_sup, shift_inf, shift_shift x]
  exact sup_le_sup (le_shift _ hd) (inf_le_inf (shift_mono_right x hr) (le_shift _ hd))

def amount (w t : ℝ) := min 1 (w/t) / 2

lemma amount_bounds {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    0 ≤ amount w t ∧ amount w t ≤ 1 := by
  unfold amount
  exact ⟨by positivity, by linarith [min_le_left 1 (w/t)]⟩

lemma amount_mul (w : ℝ) {t : ℝ} (ht : 0 < t) :
    amount w t * t ≤ w/2 := by
  rw [amount, div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right
    ((le_div_iff₀ ht).mp (min_le_right ..)) (by norm_num))

lemma price_lower_score (m : Micro) (q a v : ℝ) :
    price m q v * (1+a) ≤ price m (q-a) v := by
  rw [add_comm 1]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (price_pos ..).le) ?_
  unfold price target
  rw [show -(q - a) = -q + a by ring, Real.exp_add]
  exact le_of_eq (by ring)

/-- Lower bills at all scores down to `q−1`. -/
def RoomBelow (m : Micro) (q : ℝ) : Prop :=
  ∀ a, 0 ≤ a → a ≤ 1 → Margin m (q-a)

lemma RoomBelow.main {m : Micro} {q : ℝ} (h : RoomBelow m q) : Margin m q := by
  simpa only [sub_zero] using h 0 le_rfl zero_le_one

variable [HaveSys] [GenericKit.{0}]
  {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [Coherent B.R] [SlopeTensor B.R] {p : Nat.Primes} [(B.prime p).Central]
  (f : Festival B T R) (e : EncoreSeat (B.prime p))
  [f.lift.Sound] [BT.AptAPI.{0}] [VelocityKit.{0}] [NeutralTensor B.R] [Complete B.R]
  {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
  {m : Micro}

lemma rises_tail {l : m.Leaf} {x : Chip} {s : h.Songs p m l}
    (hd : f.Ready p) (taut : ((vox f e).vibe s).Taut x)
    {w t : ℝ} (hw : 0 < w) (ht : 0 < t)
    (play : f.Plays 64 x s t)
    {q : ℝ} (margin : RoomBelow m q) :
    Rises f e w (tail f x s q t) (price m q (low m)) (amount w t) := by
  obtain ⟨ha,hb⟩ := amount_bounds hw ht
  have p₀ := pays_tail _ _ hd taut ht le_rfl le_rfl play margin.main
  have p₁ := pays_tail _ _ hd taut ht le_rfl le_rfl play (margin _ ha hb)
  refine ⟨p₀.1,(price_pos ..).le,p₀.2.2.1,?_⟩
  refine (price_lower_score ..).trans (p₁.2.2.1.trans (face_cut ?_ _))
  rw [tail, tail, readClip _ _ _ play.reg, readClip _ _ _ play.reg]
  exact clip_shift_prefix _ _ _ (by positivity)
    (by linarith only [amount_mul w ht])

lemma rises_chip (conv : (FB.system e.C).Convolution)
    (hd : f.Ready p)
    (x : Chip) (u : TrimBits) (s : ∀ l, h.Songs p m l)
    {w t q : ℝ} (hw : 0 < w) (ht : 0 < t)
    (g : ∀ l ∈ u.leaves m, ((vox f e).vibe (s l)).Taut x ∧
      f.Plays 64 x (s l) t ∧ RoomBelow m (m.fee q l)) :
    Rises f e w (chip f x u s q t) (package m u q (low m))
      ((u.leaves m).card * amount w t) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact rises_batch conv hw _ _ _ _ fun l hl =>
    rises_tail _ _ hd (g l hl).1 hw ht (g l hl).2.1 (g l hl).2.2

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  (r : Station I l y) (A : Badges)

def total (d : I → Badge → ℝ) (i : I) (w : ℝ) :=
  ∑ b : A, Fintype.card (r.micro i b).Leaf * amount w (d i b)

omit [HaveSys] [GenericKit] [BT.AptAPI] [VelocityKit] in
lemma total_reindex (d : I → Badge → ℝ) (i : I) (w : ℝ) :
    total r A d i w =
    ∑ j ∈ r.word A i, (((⊤ : Reserve).bits j.1).leaves ((r.lens i).layer j)).card *
      amount w (d i j.1) := by
  simp only [Reserve.top_bits, TrimBits.top_leaves, Finset.card_univ]
  rw [← Finset.sum_attach]
  exact Fintype.sum_equiv (r.zoomEquiv A i) _ _ (fun _ => rfl)

lemma rises_rectangle (conv : (FB.system e.C).Convolution)
    (hd : f.Ready p)
    (d : I → Badge → ℝ) (i : I) (X : r.poses A i)
    {w : ℝ} (hw : 0 < w) (ht : ∀ b ∈ A, 0 < d i b)
    (loud : r.Loud (vox f e) ⊤ A i X)
    (g : ∀ j : r.threads ⊤ A i,
      f.Plays 64 (r.x j.1) (r.route ⊤ A i X j) (d i j.1) ∧
      RoomBelow (r.micro i j.1) (r.pitch ⊤ A i j)) :
    Rises f e w (rectangle f r A d i X)
      (bid r A i (lowB r i)) (total r A d i w) := by
  rw [bid_reindex, total_reindex]
  refine rises_batch conv hw _ _ _ _ ?_
  rintro ⟨b,z⟩ hz
  obtain ⟨hb,rfl⟩ := Badges.mem_withZoom.mp hz
  have hslot : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
  rw [signal, dite_eq_left hslot]
  refine rises_chip _ _ conv hd _ _ _ hw (ht _ hb) (fun l hl => ?_)
  let j : r.threads ⊤ A i := ⟨⟨b,hb⟩, l,hl⟩
  exact ⟨loud j, g j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
