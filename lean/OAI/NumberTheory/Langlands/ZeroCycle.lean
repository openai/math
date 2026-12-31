module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price
import Mathlib.GroupTheory.OrderOfElement

/-!
# Vanishing cycle

At every vertex and separately in each factor, the determinant of the
frame bundle vanishes rationally in the equivariant Picard group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD.Char

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

def power (c : G.Char) (n : ℕ) : G.Char where
  fn g := c.fn g ^ n
  map _ _ := by rw [map_pow,c.map]
  comp _ _ _ := by rw [c.comp,mul_pow]
  unit _ := (c.unit _).pow _

lemma cls_power (c : G.Char) (n : ℕ) :
    (c.power n).line.cls = n • c.line.cls := by
  induction n with
  | zero => rw [zero_smul]; exact cls_zero _ (fun _ => pow_zero _)
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    exact cls_add _ _ _ (fun _ => pow_succ _ _)

end OAI.NumberTheory.Langlands.AG.GD.Char

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG
open scoped TensorProduct

lemma frob_cycle_zero {E A : Type*} [Finite E] [AddCommGroup A] [Module ℚ A]
    {p : ℕ} (hp : 1 < p) (σ : Equiv.Perm E)
    (x : E → A) (h : ∀ e, x (σ e) = p • x e) (e) :
    x e = 0 := by
  have hh (m : ℕ) : x ((σ ^ m) e) = p ^ m • x e := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih, ← mul_smul, pow_succ']
  specialize hh (orderOf σ)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hh
  have ha : (1:ℚ) < (↑(p ^ (orderOf σ))) := by
    exact_mod_cast one_lt_pow₀ hp (orderOf_pos σ).ne'
  have hm : ((↑(p ^ (orderOf σ)) : ℚ) - 1) • x e = 0 := by
    rw [sub_smul,one_smul, Nat.cast_smul_eq_nsmul, ← hh, sub_self]
  exact (smul_eq_zero.mp hm).resolve_left (sub_pos.mpr ha).ne'

variable {R : Roster} (S : Shape R) (i : R.I)

lemma cls_pane_src (j) (e) :
    (S.pane i j e).src.line.cls = ((S.prevLead i j).coin e).line.cls :=
  (S.srcLift i j e).cls_eq (fun _ => S.unit_srcLift i j e)

lemma cls_vertexCoin (e : R.E) (v) :
    (S.vertexCoin i v e).line.cls = (S.vertexCoin i 0 e).line.cls := by
  induction v using Fin.induction with
  | zero => rfl
  | succ t ih =>
    rw [vertexCoin_succ,GD.Pane.cls_dst_eq_src,cls_pane_src]
    exact ih

lemma cls_start_cycle (e : R.E) :
    (S.vertexCoin i 0 (R.σ e)).line.cls = R.p • (S.vertexCoin i 0 e).line.cls := by
  let c := ((S.endLead i).coin e).det
  have he : (S.vertexCoin i 0 (R.σ e)).det = c.power R.p := by
    refine GD.Char.ext ?_
    intro A g
    change ((S.vertexCoin i 0 (R.σ e)).mat g).det = _
    rw [vertexCoin_zero_mat]
    exact ((pfrob A R.p).map_det _).symm
  have hh : c.line.cls = (S.vertexCoin i 0 e).line.cls :=
    ((S.endLift i e).cls_eq (fun _ => S.unit_endLift i e)).trans (S.cls_vertexCoin ..)
  change (S.vertexCoin i 0 (R.σ e)).det.line.cls = _
  rw [he,GD.Char.cls_power,hh]

lemma vertexCoin_cls_zero (v) (e : R.E) :
    (1:ℚ) ⊗ₜ[ℤ] (S.vertexCoin i v e).line.cls = 0 := by
  rw [S.cls_vertexCoin i e v]
  refine frob_cycle_zero (Fact.out : R.p.Prime).one_lt R.σ
    (fun e => (1:ℚ) ⊗ₜ[ℤ] (S.vertexCoin i 0 e).line.cls) ?_ e
  intro e
  rw [cls_start_cycle,TensorProduct.tmul_smul]

lemma vertexCoin_clsR_zero (v) (e : R.E) :
    EPicR.cls (S.vertexCoin i v e).line = 0 := by
  refine frob_cycle_zero (Fact.out : R.p.Prime).one_lt R.σ
    (fun e => EPicR.cls (S.vertexCoin i v e).line) ?_ e
  intro e
  rw [EPicR.cls,EPicR.cls,S.cls_vertexCoin i _ v,S.cls_vertexCoin i e v,
    cls_start_cycle,map_nsmul]

variable (j : (S.profile i).Panel)

/-- Every panel has torsion total determinant. -/
lemma pane_src_cls_zero (e) :
    (1:ℚ) ⊗ₜ[ℤ] (S.pane i j e).src.line.cls = 0 := by
  rw [cls_pane_src]
  cases j with
  | inl t => exact S.vertexCoin_cls_zero i t.castSucc e
  | inr k =>
    rw [prevLead, coin_one]
    unfold GD.Coin.line
    rw [GD.Char.cls_zero _ (fun _ => Matrix.det_one), TensorProduct.tmul_zero]

lemma pane_low_cls (e) :
    (1:ℚ) ⊗ₜ[ℤ] (S.pane i j e).low.line.cls =
      -((1:ℚ) ⊗ₜ[ℤ] (S.pane i j e).high.line.cls) := by
  have h := S.pane_src_cls_zero i j e
  rw [GD.Pane.cls_src, TensorProduct.tmul_add] at h
  exact (neg_eq_of_add_eq_zero_right h).symm

lemma pane_src_clsR_zero (e) :
    EPicR.cls (S.pane i j e).src.line = 0 := by
  rw [EPicR.cls,cls_pane_src]
  cases j with
  | inl t => exact S.vertexCoin_clsR_zero i t.castSucc e
  | inr k =>
    rw [prevLead, coin_one]
    unfold GD.Coin.line
    rw [GD.Char.cls_zero _ (fun _ => Matrix.det_one), map_zero]

lemma pane_low_clsR (e) :
    EPicR.cls (S.pane i j e).low.line =
      -EPicR.cls (S.pane i j e).high.line := by
  have h := S.pane_src_clsR_zero i j e
  rw [EPicR.cls,GD.Pane.cls_src,map_add] at h
  exact (neg_eq_of_add_eq_zero_right h).symm

private lemma det_void {k : Type} [CommRing k] {X : Space k} {G : GD X}
    {ι : Type} [Fintype ι] [DecidableEq ι] (c : G.Coin ι) (h : ι → False) :
    c.line.cls = 0 := by
  have : IsEmpty ι := ⟨h⟩
  exact GD.Char.cls_zero c.det (fun _ => Matrix.det_isEmpty)

lemma pane_void {e} (h : e ≠ ((S.profile i).step j).factor) :
    (S.pane i j e).high.line.cls = 0 ∨ (S.pane i j e).low.line.cls = 0 := by
  cases hd : ((S.profile i).step j).down
  · right; apply det_void; rintro ⟨_,hn⟩; apply hn; simp [Step.High,h,hd]
  · left; apply det_void; rintro ⟨_,hn⟩; simp [Step.High,h,hd] at hn

lemma pane_high_cls_zero {e} (h : e ≠ ((S.profile i).step j).factor) :
    (1:ℚ) ⊗ₜ[ℤ] (S.pane i j e).high.line.cls = 0 := by
  rcases S.pane_void i j h with h | h
  · rw [h, TensorProduct.tmul_zero]
  · rw [← neg_eq_zero, ← pane_low_cls,h, TensorProduct.tmul_zero]

lemma pane_high_clsR_zero {e} (h : e ≠ ((S.profile i).step j).factor) :
    EPicR.cls (S.pane i j e).high.line = 0 := by
  rcases S.pane_void i j h with h | h
  · rw [EPicR.cls,h,map_zero]
  · rw [← neg_eq_zero, ← pane_low_clsR,EPicR.cls,h,map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
