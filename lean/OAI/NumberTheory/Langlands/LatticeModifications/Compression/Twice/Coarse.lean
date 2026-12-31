module

import OAI.NumberTheory.Langlands.EN.CapAlg
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Game
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Average

/-!
# The coarse side of the two-heats comparison

Starting with coarse thermal on ℓ+n. After heating catalyst and
coarse message, activation at the coarse resolution splits the state.
Hot ℓ+n lets us reinterpret the remaining thermal on ℓ instead of n,
by reflection symmetry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Lab Canvas
variable {ι : Type} [Fintype ι] {H : Geo finiteKit} {T : ℝ}

section Reverse
private lemma mirror_avg (N : ALab finiteKit) (e : Lab.Gate N.lab N.lab)
    (reflect : ∀ a : N, e a + a = e 0)
    (z: State H N.lab) (hz : push e z = z) :
    push e (average N T z) = average N T z := by
  let a := average N T z
  symm
  apply average_eq
  · rw [high_push_iff]
    refine (high_average N T z).of_map _ ⟨Neg.neg, trivial⟩ ?_
    intro b c
    apply e.injective
    change e (b + -c) = e (e.symm (e b + c))
    rw [e.apply_symm_apply]
    have h := (reflect (b + -c)).trans (reflect b).symm
    exact add_right_cancel (h.trans (by abel))
  · intro y hy
    rw [show dist z (push e a) = dist z a by convert dist_push e z a; exact hz.symm]
    exact (proj_average N T z).min hy

private lemma rev_fin (d b : ℕ+) (i : Fin b.val) (j : Fin d.val) :
    (finProdFinEquiv (i.rev, j.rev)).val + (finProdFinEquiv (i, j)).val + 1 =
      b.val * d.val := by
  change j.rev.val + d.val * i.rev.val + (j.val + d.val * i.val) + 1 = _
  have k : j.rev.val + j.val + 1 = d.val := by rw [Fin.val_rev]; omega
  have l : i.rev.val + i.val + 1 = b.val := by rw [Fin.val_rev]; omega
  nlinarith

private lemma rev (b : Box ι) [Split H] :
    ∃ e : Lab.Gate b.noise.lab b.noise.lab,
    (∀ a, e a + a = e 0) ∧ push e (b.thermal H T) = b.thermal H T := by
  let bin : Lab.Gate b.hot b.hot := ⟨Equiv.piCongrRight (fun _ => Fin.revPerm), trivial⟩
  let slot : Lab.Gate b.cold b.cold := ⟨Equiv.piCongrRight (fun _ => Fin.revPerm), trivial⟩
  let e := b.read.trans ((bin.prod slot).trans b.read.symm)
  have h (a : b.Noise) (k) :
      (e a k).val + (a k).val + 1 = (b k).bins.val * (b k).depth.val := by
    obtain ⟨⟨i, j⟩, rfl⟩ := b.read.symm.surjective a
    simp only [e, Lab.Gate.trans_apply, Lab.Gate.apply_symm_apply]
    exact rev_fin _ _ (i k) (j k)

  have refl a : e a + a = e 0 := by
    funext k
    have z : ((0 : b.Noise) k).val = 0 := rfl
    apply Fin.ext
    have ht := h a k
    have hz := h 0 k
    rw [z] at hz
    change ((e a k) + (a k)).val = _
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Box.thermal_eq]
  refine ⟨e, refl, mirror_avg b.noise e refl _ ?_⟩
  unfold Box.pre
  unfold e
  rw [push_trans, push_push_symm, push_trans, push_prod, push_anchor, push_zero]

private lemma turn (b : Box ι) [Split H] [Control H] (ht : 0 ≤ T)
    {L : Lab finiteKit} {I : Type} (n l : I → b.Noise) (u : I → L)
    (add:∀ i j, u i = u j → l i + n i = l j + n j) :
    tile u (anchor H L T) * tile n (b.thermal H T) =
      tile u (anchor H L T) * tile l (b.thermal H T) := by
  obtain ⟨e, refl, h⟩ := rev (H := H) (T := T) b
  rw [tile_gen n e, h]
  refine (b.caps_thermal ht).high.tile_shift_sub ?_
  intro i j eq
  have hh := (refl (n i)).trans (refl (n j)).symm
  calc
    _ = n j - n i := by rw [sub_eq_sub_iff_add_eq_add, hh, add_comm]
    _ = _ := sub_eq_sub_iff_add_eq_add.mpr ((add_comm ..).trans (add i j eq).symm)

end Reverse

open Canvas Budget

variable {B : Type} {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
   {D : ALab finiteKit} {w : ℝ}
  {s : Job ι B d F C}

namespace Pair.Fit
variable {g : Game s H D w T} {p : Pair s} (h : p.Fit g)
include h

private lemma hot :
    Close (actFee d * T * √w)
      (tile id (p.splitHot g))
      ((tile p.cat (anchor H _ T) * tile p.u (anchor H _ T) * tile p.wRead (warm g.Yc T)) *
        (tile p.n (p.fb.thermal H T) * tile p.pad (0 : State H s.P))) := by
  have k := close_zero_iff.mpr (p.tile_X g)
  rw [tile_mul, tile_mul] at k -- nesting
  have a := fire k p.aPiece ((catPiece ..).comp (.fst ..)) (fun _ _ => Iff.rfl) T
  rw [heat_comp_fst] at a
  have b := fire a p.wPiece ((Piece.snd ..).comp (.fst ..)) (fun _ _ => Iff.rfl) T
  rw [heat_comp_fst, close_zero_iff] at b
  unfold splitHot splitStart
  rw [b, tile_tens]
  exact (close_tile _ h.c_heat).mul_right _

def smellFee (d : Budget) := d.L * actFee d + 4 * d.ε

omit h in
lemma tiny_smell : Tiny smellFee :=
  (tiny_actFee.mul_left tame_L).add (tiny_ε.const_mul 4)

omit h in
lemma smoke_budget (g : Game s H D w T) {r : ℝ} (hr : 0 ≤ r) :
    √(rate H C) * (r * T * √w) ≤ d.L * r * T * w := by
  rw [g.good.rate, Real.sqrt_mul g.good.pos.le]
  have l : √(Real.log (Nat.card C)) ≤ d.L :=
    Real.sqrt_le_iff.mpr ⟨d.pos.le, s.setup.log_size.trans (by nlinarith [d.one])⟩
  calc
    _ = √(Real.log (Nat.card C)) * r * T * (√w) ^ 2 := by ring
    _ ≤ _ := by
      have := g.time; have := g.good.pos
      rw [Real.sq_sqrt g.good.pos.le]
      gcongr

lemma smell [RayAPI] [Subsingleton B] :
    |entropy p.wPiece (p.splitStart g) + g.length| ≤ smellFee d * T * w := by
  have k := h.hot
  simp only [tile_mul] at k
  have a := (smoke k p.wPiece ((Piece.snd ..).comp (.fst ..))
    (fun _ _ => Iff.rfl)).trans (smoke_budget g (tiny_actFee.nonneg d))
  rw [splitHot, entropy_heat _ _ g.time, entropy_comp_fst, entropy_snd, lon_warm,
    show _ - -_ = entropy p.wPiece (p.splitStart g) + lon g.Yc by ring] at a
  have b : |lon g.Yc - g.length| ≤ 4 * (d.ε * T * w) :=
    g.active.coarse.calib.length.trans (by gcongr; exact g.active.coarse_cost)
  rw [show _ + g.length =
    entropy p.wPiece (p.splitStart g) + lon g.Yc - (lon g.Yc - g.length) by ring]
  exact (abs_sub ..).trans ((add_le_add a b).trans (le_of_eq (by unfold smellFee; ring)))

/- Complementary coordinate bookkeeping; also used for the lower bound. -/
omit h [AddCommGroup B] in
lemma n_compl (p : Pair s) (i j : p.Room) :
    p.nPiece.compl i = p.nPiece.compl j ↔
      p.cat i = p.cat j ∧ p.wRead i = p.wRead j ∧ p.pad i = p.pad j ∧ p.ell i = p.ell j := by
  change ((p.cat i, (p.t i, p.r i)), p.wRead i, p.rest i, p.pad i) =
    ((p.cat j, (p.t j, p.r j)), p.wRead j, p.rest j, p.pad j) ↔ _
  rw [ell, ell, p.pack.injective.eq_iff]
  simp only [Prod.mk.injEq]
  erw [Prod.mk.injEq,Prod.mk.injEq]
  tauto

def coarseFee (d : Budget) := actFee d + cutFee d

omit h in
lemma tiny_coarse : Tiny coarseFee := tiny_actFee.add tiny_cutFee

lemma coarse [ReadingComparisonResults] :
    dist (p.splitCoarse g) (p.lift T g.target) ≤ coarseFee d * T * √w := by
  let := g.good.split
  let := g.good.control
  let plus i := p.ell i + p.n i
  let L := tile p.ell (p.fb.thermal H T)
  let U (t) := tile plus (anchor H p.N t)
  let Z :=
    tile p.cat (anchor H p.A T) *
    tile p.wRead (warm g.Yc T) *
    tile p.pad (0 : State H s.P)
  have hot' : Close (actFee d * T * √w) (tile id (p.splitHot g)) (U T * (Z * L)) := by
    rw [← mul_left_comm Z]
    unfold U L Z
    rw [← turn p.fb g.time p.n p.ell plus (fun _ _ => id),
      tile_anchor_congr (g := p.u) p.bridge (fun _ => rfl)]
    convert h.hot using 1
    exact (show ∀ a b c d n : Canvas H p.Room, a*b*d*(c*n) = a*c*b*(n*d) by
      intros; ac_rfl) _ _ _ _ _

  have cool : Close (actFee d * T * √w) (tile id (p.splitCoarse g)) (U 0 * (Z * L)) := by
    unfold U Z L at hot'
    simp only [tile_mul] at hot'
    have k := ice hot' p.nPiece (.fst ..) (by
      intro i j
      rw [n_compl]
      change _ ↔ (((p.cat i, p.wRead i), p.pad i), p.ell i) =
        (((p.cat j, p.wRead j), p.pad j), p.ell j)
      simp only [Prod.mk.injEq, and_assoc]) g.time
    rw [cool_fst g.time, warm_anchor, add_neg_cancel] at k
    exact k
  let N := tile p.n (0 : State H p.N)
  have drop : L * U 0 = L * N := by
    symm
    unfold N
    rw [← anchor_zero]
    refine (p.fb.caps_thermal g.time).low.tile_shift
      (high_anchor H (Shift.reg _) le_rfl) p.ell ?_
    intro i
    exact add_comm _ _
  rw [mul_comm (U 0), mul_assoc Z, drop] at cool
  rw [← close_id_iff, p.tile_lift, Game.target, tile_tens, tile_tens, coarseFee, add_mul, add_mul]
  refine cool.trans ?_
  convert ((p.pack_fine g.good g.time p.rest p.t p.r).mul_right N).mul_left Z using 1
  · rfl
  change
    _ * _ *
      (tile p.wRead (warm g.Yc T) * (tile p.rest (s.Rst.thermal H T) *
        tile p.pad (0 : State H s.P))) = _
  unfold Z N
  ac_rfl

end Pair.Fit
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
