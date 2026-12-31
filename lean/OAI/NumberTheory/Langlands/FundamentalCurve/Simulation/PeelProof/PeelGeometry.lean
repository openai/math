module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelProof.PeelSim

/-!
# Cylinder geometry for peeling

Square-quotient test costs. The rank loss along delivery.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelProof

open scoped Ac Tensor Topology
open Filter

variable {C D : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
  {i : TFun C D} {I : C → Type} {o : Ops I} {t : Truth i o}
  {F : Filter (Sim I)}
  {X Y : C}

section Cylinders

variable {H H' X' Y' : C}

lemma left_rank (U : Sb (H ⊗ₒ X)) (Y : C) :
    rk (leftCyl U Y) = rk U * len C Y := by
  rw [leftCyl, hom_rank, Sb.rk_tRight_sub]

lemma right_rank (X : C) (U : Sb (H ⊗ₒ Y)) :
    rk (rightCyl X U) = rk U * len C X := by
  unfold rightCyl
  rw [← left_rank]
  exact hom_rank ((tLeft H).iso _) _

lemma left_push (U : Sb (H ⊗ₒ X)) (h : Mor H H') (f : Mor X X') {g : Mor Y Y'}
    (hg : g.Epic) :
    (h ⊗ₐ (f ⊗ₐ g)).push (leftCyl U Y) = leftCyl ((h ⊗ₐ f).push U) Y' := by
  rw [leftCyl, leftCyl, ← Mor.seq_push, ← tAssoc_nat, Mor.seq_push,
    ← Sb.tensor_top, Sb.push_tensor, Mor.push_top, hg.range, Sb.tensor_top]

lemma right_push {f : Mor X X'} (hf : f.Epic) (g : Mor Y Y') (U : Sb (H ⊗ₒ Y)) :
    (H ◁ₐ (f ⊗ₐ g)).push (rightCyl X U) = rightCyl X' ((H ◁ₐ g).push U) := by
  rw [rightCyl, rightCyl, ← Mor.seq_push, ← wl_seq, ← tBraid_nat, wl_seq,
    Mor.seq_push, left_push _ _ _ hf]

end Cylinders

variable {V : D}

/-- Observed bench rank after applying q. -/
def loss (j : Bench i o) (q : Mor (i Y) V) (y : I Y) : ℝ :=
  rk ((j.H ◁ₐ q).push (j.cut y))

def square (q : Mor (i Y) V) : Mor (i (Y ⊗ₒ Y)) (V ⊗ₒ V) :=
  (i.mul Y Y).inv ≫ₐ q ⊗ₐ q

omit [Measured C] [TensorMeasured C] in
lemma square_loss {q : Mor (i Y) V} (hq : q.Epic) (j : Bench i o) (y : I Y) :
    loss j (square q) (o.both y y) + loss j (square q) (either o y y) ≤
      loss j q y * len D V + loss j q y * len D V := by
  let p := j.H ◁ₐ (q ⊗ₐ q)
  have e (z) : loss j (square q) z = rk (p.push (pairRead i j.H (j.cut z))) := by
    rw [loss, square, wl_seq, Mor.seq_push]; rfl
  rw [e, e, bench_either, Mor.push_sup, add_comm]
  calc
    _ ≤ _ := add_le_add le_rfl (rk_mono (le_inf
      (p.push_mono ((j.both y y).trans inf_le_left))
      (p.push_mono ((j.both y y).trans inf_le_right))))
    _ = _ := by
      rw [rk_sup_add_rk_inf, left_push _ _ _ hq, right_push hq, left_rank, right_rank]
      rfl

omit [TensorMeasured C] in
lemma left_passthrough (c : Compared i) {q : Mor (i Y) V} (hq : q.Epic)
    {H : C} (U : Sb (H ⊗ₒ X)) :
    (addLeft H (addLeft X q)).push (i.toAF.sub (leftCyl U Y)) =
      leftCyl ((i.mul H X).inv.push (i.toAF.sub U)) V := by
  rw [leftCyl, ← Sb.tensor_top, c.exact.sub_push, i.sub_tensor c.exact.rightExact, AF.sub_top]
  set W := (i.mul H X).inv.push (i.toAF.sub U)
  have e : (i.toAF.sub U).tensor (⊤ : Sb (i Y)) =
      ((i.mul H X).hom ▷ₐ i Y).push (W.tensor ⊤) := by
    unfold W
    rw [Sb.push_tensor, Mor.aid_push, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]
  rw [e, ← Mor.seq_push (i.mul _ _).hom, ← Mor.seq_push (_ ▷ₐ _), i.assoc,
    ← Mor.seq_push, addLeft, Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv_seq,
    ← wl_seq, addLeft, IsoA.hom_inv_seq, Mor.seq_push, Sb.tensor_top, ← leftCyl,
    left_push _ _ _ hq, tMap_aid, Mor.aid_push]

omit [TensorMeasured C] in
lemma delivered_drop (c : Compared i) {q : Mor (i Y) V} (hq : q.Epic)
    (B : Home o) (j : Bench i o) (f : Mor (i B.H) j.H) (x : I X) (y : I Y)
    (d : delivered B j f (o.both x y) ≤ j.cut (o.both x y)) :
    rk ((addLeft B.H (addLeft X q)).push (i.toAF.sub (B.cut (o.both x y)))) ≤
      rk (B.cut x) * len D V -
        (rk (delivered B j f x) * len D V - loss j q y * len C X) := by
  -- After projecting, the old AND still lies in a left cylinder.
  set A := (addLeft B.H (addLeft X q)).push (i.toAF.sub (B.cut (o.both x y)))
  let L := leftCyl ((i.mul B.H X).inv.push (i.toAF.sub (B.cut x))) V
  have al : A ≤ L := by
    unfold L
    rw [← left_passthrough c hq]
    exact Mor.push_mono _ (i.toAF.sub_mono ((home_both B x y).trans inf_le_left))
  -- Delivery: the left cylinder maps onto the corresponding left
  -- cylinder, while AND maps into a right cylinder.
  let g := f ▷ₐ (i X ⊗ₒ V)
  have epi (P : D) : (aid P).Epic := (IsoA.refl P).hom_epic
  have gl : g.push L = leftCyl (delivered B j f x) V := by
    unfold g L delivered
    rw [← tMap_aid, left_push _ _ _ (epi _), Mor.seq_push]
  have ga : g.push A ≤ rightCyl (i X) ((j.H ◁ₐ q).push (j.cut y)) := calc
    _ = (j.H ◁ₐ addLeft X q).push (delivered B j f (o.both x y)) := by
      unfold g A
      rw [delivered, ← Mor.seq_push, ← Mor.seq_push, addLeft, Mor.seq_assoc,
        wl_seq_wr, Mor.seq_assoc, wr_seq_wl]
    _ ≤ (j.H ◁ₐ addLeft X q).push (j.cut (o.both x y)) := Mor.push_mono _ d
    _ ≤ _ := by
      rw [addLeft, wl_seq, Mor.seq_push, ← right_push (epi (i X))]
      exact Mor.push_mono _ ((j.both x y).trans inf_le_right)
  -- Gap contraction.
  have gp := g.gap_push L A
  rw [gap, gap, inf_eq_right.mpr al, inf_eq_right.mpr (g.push_mono al),
    gl, left_rank] at gp
  have lo : rk L = rk (B.cut x) * len D V := by
    unfold L
    rw [left_rank, inv_rank, sub_rank c]
  have hi : rk (g.push A) ≤ loss j q y * len C X := (rk_mono ga).trans_eq (by
    rw [right_rank, c.size, loss])
  linarith only [gp, lo, hi]

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelProof
