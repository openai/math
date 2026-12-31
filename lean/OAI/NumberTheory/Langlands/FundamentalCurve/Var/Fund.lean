module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Bank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Ride
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Comb

/-!
# Fund: scroll at disjoint-bank endpoint
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n d : Machine D.P} {E F G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}

def ModeAlg.point (M : ModeAlg) {ι κ : Type} (Z : M.Rect ι κ) (j : κ) :=
  Z.submatrix id (pick j)

abbrev Machine.Emb.inSeat (m : Machine D.P) {A : Shape} (j : A.pos) :
    (m.plus .leaf).Emb (m.plus A) :=
  ⟨(Function.Embedding.refl _).sumMap (pick j), .refl _⟩

namespace Voice

variable {q l : ℝ}
def taxes (V : Voice D) {J : Type} [Fintype J] (X : M.Sq m.A.pos)
    (Z : M.Rect m.A.pos J) (a b : ℝ) (T : Rule m E) :=
  ∑ j, V.tax X (M.point Z j) a b T

namespace Stamp
variable (s : V.Stamp q l) {Z : M.Rect m.A.pos A.pos}

def fund (X : M.Sq m.A.pos) (Z : M.Rect m.A.pos A.pos) (T : Rule m E) :=
  D.mass (D.scroll (s.bank (sndA m.A A)) (fun _ => .inr (0,l)) (T.extend (.plus m A)))
    (M.attach X Z (q • M.eye _))

variable [SurfaceTheorem]
variable (h : D.Legal (m.plus A) (M.attach X Z (q • M.eye _)))
include h
lemma le_fund (ht : D.Formula T) (hu : D.Formula U) (hl : 0 ≤ l) :
    s.fund X Z T ≤ s.fund X Z U + D.short T U X * l ^ Fintype.card A.pos := by
  let c := s.bank (sndA m.A A)
  have atT := Arc.scroll_formula (ht.extend (.plus m A)) c (fun _ => .inr (0,l))
  have atU := Arc.scroll_formula (hu.extend (.plus m A)) c (fun _ => .inr (0,l))
  have e := h.short_scroll (ht.extend (.plus m A)) (hu.extend (.plus m A)) c
    (fun _ => .inr (0,l))
  rw [h.short_extend (D.free_plus ..) ht hu, Arc.paylen] at e
  erw [Meter.initial_len D.meter (s.covers _ hl)] at e
  exact le_add_of_sub_left_le
    ((sub_le_sub_left (h.weigh_mono (atT.inf atU) atU inf_le_right) _).trans e)

variable [PriceTheorem]

lemma counter (v : V.Regulated) {i : (m.plus A).Emb n} (hi : D.At i (M.attach X Z (q • M.eye _))) (j : A.pos) :
    V.Teller X (M.point Z j) ((Machine.Emb.plus m A).trans i)
      (s.cashier v hi.green (((pick j).trans (sndA ..)).trans i.a)) := by
  let k := Machine.Emb.inSeat m j
  have t := v.fit s.live (h.restrict k) (hi.restrict
    (D.free_of_surj k (fun x => ⟨x,rfl⟩)))
  rw [s.col,M.mul_eye] at t
  exact t

lemma receipts (v : V.Regulated) {i : (m.plus A).Emb n} (hi : D.At i (M.attach X Z (q • M.eye _)))
    (ht : D.Formula T) (r t) :
    Network.fees (fun j : A.pos => s.cashier v hi.green
      (((pick j).trans (sndA ..)).trans i.a)) r t (T n ((Machine.Emb.plus m A).trans i)) =
      V.taxes X Z r t T * D.S.total n := by
  rw [taxes,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => (s.counter h v hi j).fee r t ht)

lemma acc (v : V.Regulated) (k : Comb A) (ht : D.Formula T)
    {r L : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hrl : r ≤ l-1) (hL : l ^ Fintype.card A.pos ≤ L) :
    Acc L r (Fintype.card A.pos) (D.mass T X - s.fund X Z T)
      (V.taxes X Z r r T) (V.taxes X Z 1 (l-1) T) := by
  obtain ⟨n,i,hi⟩ := h.exists_at
  suffices e : Acc L r (Fintype.card A.pos) ((D.mass T X - s.fund X Z T) * D.S.total n)
      (V.taxes X Z r r T * D.S.total n) (V.taxes X Z 1 (l-1) T * D.S.total n) by
    simpa [hi.pos.ne'] using e.scale (inv_nonneg.mpr hi.pos.le)
  have hj : D.At ((Machine.Emb.plus m A).trans i) X := hi.restrict (D.free_plus ..)
  rw [sub_mul,fund,
    ← hi.rank h (Arc.scroll_formula (ht.extend (.plus m A)) ..),
    ← s.receipts h v hi ht, ← s.receipts h v hi ht]
  erw [← hj.rank h.plus_left ht]
  refine (s.network v hi.green ((sndA ..).trans i.a) (by linarith) ?_).total
    k hr hr1 hrl hL _ (ht.le ..)
  change (D.cov i).submatrix (sndA m.A A) (sndA m.A A) = _
  rw [hi.cov]; rfl

end Stamp
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
