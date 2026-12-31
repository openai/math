module

import OAI.NumberTheory.Langlands.EN.CapAlg
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LevelTransfer
import OAI.NumberTheory.Langlands.FinLaw.Integer

/-!
# A low-entropy coordinate change

An inner fine-noise shift is tiny compared to the harbor mesh. In
the atlas we will reproduce it by moving only the offset. Correction
is an integer carry with small entropy. Here we price the change on
the input by caps, before any heating.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

namespace Harbor
open FinLaw
variable {p : Pair s} {g : Game s H D w T} (h : Harbor g p)

abbrev Z := h.atlas.Offset
abbrev K := h.mid.b.Noise
abbrev Bix := h.atlas.Tile
abbrev M := h.mid.b.mesh s.c.σ
abbrev netW := warp h.L h.M
abbrev nn (p : Pair s) := p.lb.noise.lab

def row (r : h.Z) : h.atlas.XYZ ≃ p.L :=
  h.atlas.pack.toEquiv.trans (Equiv.subRight (p.cb.loc h.atlas.pos (h.atlas.r r)))

omit [AddCommGroup B] in
lemma shift_mem (p : Pair s) (n : nn p) :
    p.inner n ∈ net (p.cb.mesh s.c.σ) := by
  rw [p.cm_mesh]
  exact p.inner_mem n

def slip (n : nn p) : h.Z ≃ h.Z :=
  (h.atlas.offsets.add (shift_mem p n)).equiv h.atlas.offsets

def err (n : nn p) (z : h.Z) :=
  h.atlas.r z + p.inner n - h.atlas.r (h.slip n z)

lemma err_mem (n z) : h.err n z ∈ h.netW :=
  ((h.atlas.offsets.add (shift_mem p n)).equiv_spec h.atlas.offsets z).symm.mem

def miss (n : nn p) (z : h.Z) : p.L := p.cb.loc h.atlas.pos (h.err n z)

lemma row_move (r k t z n) :
    h.row r (k, t, h.slip n z) + h.miss n z =
      h.row r (k, t, z) + p.bump n := by
  change h.atlas.line k t r _ + _ = h.atlas.line k t r _ + _
  rw [Atlas.line, Atlas.line, sub_add_eq_add_sub, sub_add_eq_add_sub]
  congr 1
  rw [Atlas.pack_loc, Atlas.pack_loc, miss, Pair.bump,
    ← p.cb.loc_add _ (h.atlas.trans_point.mem _) (h.atlas.mesh (h.err_mem _ _)),
    ← p.cb.loc_add _ (h.atlas.trans_point.mem _) (shift_mem p _)]
  congr 1
  unfold Atlas.point err
  dsimp only
  abel

private lemma drift_bit {α : Type} [Finite α] [Nonempty α] (e : α ≃ α)
    (c : α → ℤ) (x : α → ℝ) {s m : ℝ} (pos : 0 < m)
    (range:∀ a, x a ∈ Set.Ico 0 m)
    (add:∀ a, c a * m = x a + s - x (e a)) :
    (unif α).expect (fun a => |(c a : ℝ)|) * m=|s| := by
  have mean : (unif α).expect (fun a => (c a : ℝ) * m) = s := by
    simp_rw [add]
    rw [expect_sub, expect_add, expect_const, ← expect_map _ e x, map_unif_equiv]
    ring
  rw [← expect_mul_const]
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h, ← mean]
    refine expect_congr _ ?_
    intro a _
    rw [abs_of_nonneg]
    have k := tick_nonneg pos (int_mul_tick m (c a))
      (by linarith [add a, (range a).1, (range (e a)).2])
    exact nonneg_of_mul_nonneg_left k pos
  · rw [abs_of_nonpos h, ← mean, ← expect_neg]
    refine expect_congr _ ?_
    intro a _
    rw [abs_of_nonpos, neg_mul]
    have k := tick_nonneg pos ((ticks m).neg_mem (int_mul_tick m (c a)))
      (by linarith [add a, (range a).2, (range (e a)).1])
    exact nonpos_of_mul_nonpos_left (by linarith) pos

def odds (d : Budget) := d.L * (9 * (10 * d.δ) ^ (2 / 3 : ℝ))

lemma tiny_odds : Tiny odds :=
  (((tiny_δ.const_mul 10).rpow (2 / 3)).const_mul 9).mul_left tame_L

private lemma small (n) (i) : |h.L.symm (p.inner n) i| ≤ 10 * d.δ * h.M i := by
  have k := h.gentle.back.upper (p.inner n)
  rw [s.setup.coarse, scaled_const s.σ_pos, scaled_const s.σ_pos,
    ← mul_div_assoc, div_le_div_iff_of_pos_right s.σ_pos] at k
  calc
    _ ≤ ‖h.L.symm (p.inner n)‖ := norm_le_pi_norm .. 
    _ ≤ 5 * s.τ := k.trans (mul_le_mul (by linarith [d.δ_le]) (p.inner_le n)
      (norm_nonneg _) (by norm_num))
    _ ≤ _ := by linarith [h.ratio i]

lemma entropy_miss :
    (unif (nn p × h.Z)).entropy (fun x => h.miss x.1 x.2) ≤ odds d := by
  choose c eq using fun (n : nn p) (z : h.Z) (i : ι) =>
    mem_ticks.mp ((mem_warp.mp (h.err_mem n z)) i)
  let P := unif (nn p × h.Z)
  have ref : P.Refines (fun x => c x.1 x.2) (fun x => h.miss x.1 x.2) := by
    intro x _ y _ e
    unfold miss
    refine congrArg (fun v => p.cb.loc h.atlas.pos v) ?_
    refine h.L.symm.injective ?_
    funext i
    change c x.1 x.2 = c y.1 y.2 at e
    rw [eq, eq, e]
  refine ref.entropy_le.trans ((P.entropy_joint_le
    (fun i x => c x.1 x.2 i)).trans ?_)
  unfold odds
  have := d.δ_pos

  apply le_trans _ (mul_le_mul_of_nonneg_right s.setup.dim (by positivity))
  rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => P.entropy_int_le_pow _ ?_
  unfold P
  rw [unif_prod, expect_prod]
  refine expect_le _ fun n _ => ?_
  have pos : 0 < h.M i := h.mid.b.mesh_pos (Pair.c_pos s) i
  apply le_of_mul_le_mul_right _ pos
  apply le_trans _ (small h n i)
  apply le_of_eq
  refine drift_bit (h.slip n) (fun z => c n z i) (fun z => h.L.symm (h.atlas.r z) i)
    pos (fun z => h.inside z i) ?_
  intro z
  have a := (eq n z i).symm
  rwa [err, map_sub, map_add, Pi.sub_apply, Pi.add_apply] at a

private abbrev Frame :=
  (p.A.prod (C.prod (h.mid.b.noise.lab.prod h.Bix))).prod ((nn p).prod h.Z)

private def encode (f : p.A → nn p → (h.atlas.XYZ ≃ p.L)) :
    Lab.Gate h.Frame ((p.cs.label C).prod (nn p)) where
  toEquiv := {
    toFun i := (((i.1.1, f i.1.1 i.2.1 (i.1.2.2.1, i.1.2.2.2, i.2.2)), i.1.2.1), i.2.1)
    invFun i :=
      let a := (f i.1.1.1 i.2).symm i.1.1.2
      ((i.1.1.1, i.1.2, a.1, a.2.1), i.2, a.2.2)
    left_inv := by intro i; simp
    right_inv := by intro i; simp
  }
  isMap' := trivial

def slipFee (d : Budget) := 4 * √(odds d)

lemma tiny_slip : Tiny slipFee := tiny_odds.sqrt.const_mul 4

lemma slide [ReadingComparisonResults]
    (recall : p.A → h.Z)
    (x : State H (p.cs.label C)) (ready : Ready p.a.C p.cb.noise T x)
    {I : Type} (a : I→p.A) (c : I→C) (k : I→h.K) (t : I→h.Bix) (z : I→h.Z) (n : I→nn p) :
    Close (slipFee d * T * √w)
      (tile (fun i => ((a i, h.row (recall (a i)) (k i, t i, z i) + p.bump (n i)), c i)) x *
        tile n (p.lb.thermal H T))

      (tile (fun i => ((a i, h.row (recall (a i)) (k i, t i, h.slip (n i) (z i))), c i)) x *
        tile n (p.lb.thermal H T)) := by
  let := g.good.split
  let := g.good.control
  let rhs := h.encode (fun a n =>
    (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (h.slip n))).trans
      (h.row (recall a)))
  let lhs := h.encode (fun a n => (h.row (recall a)).trans (Equiv.addRight (p.bump n)))
  let step := rhs.symm.trans lhs
  let atI (i : I) : h.Frame := ((a i, c i, k i, t i), n i, z i)
  apply Close.symm
  change Close _ (tile (fun i => rhs (atI i)) (x ⊗ₑ p.lb.thermal H T))
    (tile (fun i => lhs (atI i)) (x ⊗ₑ p.lb.thermal H T))
  have move i : step (rhs i) = lhs i := by simp [step]
  rw [tile_gen (fun i => rhs (atI i)) step]
  simp only [move]
  apply close_tile
  let take := (Piece.snd ..).pull rhs.symm
  let δ i := h.miss (take i).1 (take i).2
  refine (g.good.change g.time
    (ready.low.tens (p.lb.caps_thermal g.time).lowAll)
    (High.onFst ready.noise _) step δ ?_).trans ?_
  · intro i
    obtain ⟨i, rfl⟩ := rhs.surjective i
    rw [move]
    have eq : δ (rhs i) = h.miss i.2.1 i.2.2 := by simp [δ, take]
    rw [eq]
    exact Prod.ext (Prod.ext (Prod.ext rfl (h.row_move ..).symm) rfl) rfl

  · have := g.time; unfold slipFee
    gcongr
    exact (entropy_piece_comp take (fun x => h.miss x.1 x.2)).trans_le h.entropy_miss

end Harbor
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
