module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Spark
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Bridge from a change of table to a tower rotation

Use pressure in both directions, paying a negligible surcharge for
piecewise relabeling of test flags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable {A : Alphabet} {Y : Shape K}

lemma pair_rotate (h : F.SlotLaw) (q : Pixel Y) (g : q.pane → Equiv.Perm A)
    (x y : (F.slot Y).Flag A) :
    (q.rotate g x).pair (q.rotate g y) = x.pair y := by
  rw [(q.split h).pair_eq, (q.split h).pair_eq x y]
  simp only [q.proj_rotate h, rename, Rack.pair_run]

lemma rotate_symm (h : F.SlotLaw) (q : Pixel Y) (g : q.pane → Equiv.Perm A)
    (x : (F.slot Y).Flag A) :
    q.rotate g (q.rotate (fun i => (g i).symm) x) = x := by
  rw [← q.rotate_trans h]
  simpa using! q.rotate_one h x

namespace Pool
variable (p : Pool F C f s (c.fuel s))

def trial (x : f.Fire s S A) := F.reply p.Y (p.h.spark x)

lemma trial_range (x : f.Fire s S A) : (p.trial x).InRange 0 1 :=
  (F.reduce _).flag_inRange (p.h.ready.sound.range_resp (p.h.bank s) _)

/-- Absolute pressure slack. -/
def slack := p.den * c.z (-50000000)


lemma pressure (x : f.Fire s S A) :
    (∀ z : (F.slot p.Y).Flag A, z.InRange 0 1 →
      (↑(p.pulse x z) : EReal) ≤ (F.fee p.Y).pay z +
        ↑(p.den * (p.trial x).pair z + p.slack : ℝ)) ∧
    ((F.fee p.Y).pay (p.trial x) + ↑(p.den * (p.trial x).pair (p.trial x) : ℝ) ≤
      ↑(p.pulse x (p.trial x) + p.slack : ℝ)) := by
  have eqd : (f.bank s).mass * p.Y.mass = p.den :=
    congrArg₂ (· * ·) (p.h.bank_mass _) (p.h.tower_mass _)
  have h := p.h.ready.sound.pressure (p.h.bank s) _ _ (p.h.fuel_ok x)
    p.Y rfl (p.h.tower s).reg (p.h.disjoint _) (f.ribbon.short (c.head_good s) _)
    p.d p.spray _ (unitPartition _)
    (fun _ => (p.h.bank s).reg) (fun _ => f.ribbon.short (c.fuel_good s) _)
  dsimp only at h
  rw [eqd] at h
  constructor
  · intro z hz
    apply (h.1 z hz).trans
    refine add_le_add le_rfl (EReal.coe_le_coe ?_)
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    tropical unfold [slack, Tempo.z] [p.den_floor, p.h.big.stock, p.h.bank_other s,
      p.h.tower_mass s, p.h.tower_other s, p.Y.otherMass_nonneg]
  · apply h.2.trans
    apply EReal.coe_le_coe
    rw [add_assoc, add_assoc]
    refine add_le_add le_rfl ?_
    tropical unfold [slack, pulse, Tempo.z] [p.den_floor, p.h.big.stock, p.h.tower_energy s,
      p.h.bank_mass s, p.h.tower_other s, p.pulse_one x, p.eps_le]

lemma pay_rotate (g : p.yPix.pane → Equiv.Perm A)
    (z : (F.slot p.Y).Flag A) (hz : z.InRange 0 1) :
    (F.fee p.Y).pay (p.yPix.rotate g z) ≤
      (F.fee p.Y).pay z + ↑p.slack := by
  have h := p.yPix.toll_rotate_le p.h.slot g z (p.h.tower s).reg
    (p.h.panes (c.head_good s) s.flip) (R := 0) (b := 1) (by norm_num) (by simpa)
  simp only [Fee.toll, zero_mul, EReal.coe_zero, add_zero, one_mul] at h
  refine h.trans (add_le_add le_rfl (EReal.coe_le_coe ?_))
  tropical unfold [slack, Tempo.z] [p.den_floor, p.h.big.stock, p.h.tower_panes s,
    p.h.tower_mass s, p.h.tower_other s]

/-- Condition for transfer in the bank pool. -/
def Ties (x y : f.Fire s S A) (g : p.yPix.pane → Equiv.Perm A) : Prop :=
  ∀ e, 0 < p.edgeWt e →
    mist (rename (g e.2.2) (x e.2.1)) (y e.2.1) ≤ c.z (-100000000)

variable {p}
variable {x y : f.Fire s S A} {g : p.yPix.pane → Equiv.Perm A}

lemma Ties.symm (h : p.Ties x y g) : p.Ties y x (fun i => (g i).symm) := by
  intro e he
  rw [← mist_rename _ _ (g e.2.2), ← rename_trans]

  have hs : Equiv.trans (g e.2.2) (g e.2.2).symm = (1 : Equiv.Perm A) := by ext; simp
  dsimp
  rw [hs, rename_one, mist_comm]
  exact h e he

private lemma cancel {a b u v e : ℝ} {P Q : EReal}
    (h₁ : a ≤ b + e) (h₂ : Q ≤ P + ↑e)
    (h₃ : (↑b : EReal) ≤ Q + ↑(v + e : ℝ))
    (h₄ : P + ↑u ≤ ↑(a + e : ℝ)) : u ≤ v + 4*e := by
  have h : (↑b : EReal) + ↑u ≤ ↑(a+e : ℝ) + ↑e + ↑(v+e : ℝ) := by
    apply (add_le_add_left (h₃.trans (add_le_add_left h₂ _)) _).trans
    rw [add_right_comm _ _ (↑u : EReal), add_right_comm P _ (↑u : EReal)]
    exact add_le_add_left (add_le_add_left h₄ _) _
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith

lemma Ties.test (h : p.Ties x y g) :
    (p.trial x).pair (p.trial x) ≤
      (p.trial y).pair (p.yPix.rotate g (p.trial x)) + 4*c.z (-50000000) := by
  apply le_of_mul_le_mul_left _ p.den_pos
  rw [mul_add, mul_left_comm _ 4]
  exact cancel (p.pulse_rotate x y g h _ (p.trial_range x))
    (p.pay_rotate g _ (p.trial_range x))
    ((p.pressure y).1 _ (p.yPix.rotate_inRange p.h.slot _ _ (p.trial_range x)))
    (p.pressure x).2

lemma Ties.trials (h : p.Ties x y g) :
    dist (p.yPix.rotate g (p.trial x)) (p.trial y) ≤ c.z (-20000000) := by
  let z := p.yPix.rotate g (p.trial x)
  have hd : dist z (p.trial y) ^ 2 ≤ 8 * c.z (-50000000) := by
    change z.d2 (p.trial y) ^ 2 ≤ _
    rw [Score.d2_sq z.l2 (p.trial y).l2]
    have h₁ := h.test
    rw [← pair_rotate p.h.slot p.yPix g (p.trial x) (p.trial x),
      Score.pair_comm (p.trial y).toScore] at h₁
    have h₂ := h.symm.test
    rw [← pair_rotate p.h.slot p.yPix g (p.trial x), rotate_symm p.h.slot] at h₂
    linarith only [h₁,h₂]
  have hz : 0 ≤ dist z (p.trial y) := dist_nonneg
  tropical unfold [Tempo.z] [hd, hz, p.h.big.stock]

lemma Ties.flares (h : p.Ties x y g) :
    mist (p.yPix.rotate g ((F.reduce p.Y).flag (p.h.flare x)))
      ((F.reduce p.Y).flag (p.h.flare y)) ≤ c.z (-10000000) := by
  let affine (z : (F.slot p.Y).Flag A) :=
    (z.scale (2*c.depth)).addConst (-c.depth)
  have eq (z : (F.slot p.Y).Flag A) : p.yPix.rotate g (affine z) =
      affine (p.yPix.rotate g z) := by
    apply p.yPix.flag_ext p.h.slot
    intro i
    simp [affine, p.yPix.proj_rotate p.h.slot, rename]
  rw [p.h.flare_slot, p.h.flare_slot]
  change mist (p.yPix.rotate g (affine (p.trial x))) (affine (p.trial y)) ≤ _
  rw [eq]
  have he : 0 ≤ 2*c.depth := by tropical [c.depth_pos]
  apply ((mist_addConst _ _ _).trans (mist_scale _ _ he)).trans
  tropical unfold [Tempo.depth, Tempo.z] [(mist_le_dist ..).trans h.trials, p.h.big.stock]

lemma Ties.transmit (h : p.Ties x y g) (q : Pool F C f s b) (hb : FitsBand c.T b) :
    q.gap (fun e => rename (g e.2.2) (q.west (p.h.flare x) e)) (q.west (p.h.flare y)) ≤
      c.z (-500000) := by
  let u := p.h.flare x
  let v := p.h.flare y
  apply (q.gap_triangle4 _ (fun e => rename (g e.2.2) (q.east u e)) (q.east v) _).trans
  have he : q.gap (fun e => rename (g e.2.2) (q.east u e)) (q.east v) ≤
      2 * c.z (-10000000) := by
    unfold east
    rw [← q.seeR_rotate]
    exact (q.seeR_le ..).trans (mul_le_mul_of_nonneg_left h.flares zero_le_two)
  rw [q.gap_rename, q.gap_comm (q.east v)]
  tropical unfold [Tempo.z] [q.flare_transfer hb x, he, q.flare_transfer hb y, p.h.big.stock]

lemma Ties.bridge (h : p.Ties x y g)
    (hx : ∀ i, Tail (x i) (c.M^500)) (hy : ∀ i, Tail (y i) (c.M^500))
    (q : Pool F C f s b) (hb : FitsBand c.T b) :
    q.gap (fun e => rename (g e.2.2) (q.west (p.h.echo x) e)) (q.west (p.h.echo y)) ≤
      c.z (-9000) := by
  apply (q.gap_triangle4 _
    (fun e => rename (g e.2.2) (q.west (p.h.flare x) e)) (q.west (p.h.flare y)) _).trans
  rw [q.gap_rename, q.gap_comm (q.west (p.h.echo x))]
  apply (add_le_add (add_le_add (q.west_le _ _) (h.transmit q hb)) (q.west_le _ _)).trans
  tropical unfold [Tempo.z, Tempo.depth] [(mist_le_dist ..).trans (p.h.dist_flare hx),
    (mist_le_dist ..).trans (p.h.dist_flare hy), p.h.big.stock]

end Pool
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
