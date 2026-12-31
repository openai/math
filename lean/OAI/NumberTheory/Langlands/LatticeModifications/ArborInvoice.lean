module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Stripe
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic
public import OAI.NumberTheory.Langlands.LatticeModifications.SocketLat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Wiring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pane
import OAI.NumberTheory.Langlands.AG.GD.Coin.CoinDet

/-!
# Socket presentations of panel receipts

At a wire, an elementary diagonal transition gives either the high
or the low line of the pane as a lattice quotient. This file
computes the individual relative classes for edges or their reverses
(depending on direction), and for their duals. We don't need a
general duality theorem for relative Picard classes.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Cable GhostSystem.Lat
open scoped Matrix

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] {X : Space k} {G : GD X}
    {E : Type} {a b : Socket p G n E}

lemma Cable.Socket.standard (a : Socket p G n E) (e : E) : Standard (a.std e) :=
  fun _ _ _ => rfl

lemma GhostSystem.Lat.Ink.dual {e : E} {c : G.Coin (Fin n)}
    (h : Ink (a.system e) c) : Ink (a.dual.system e) c.mirror := by
  intro A _ g
  obtain ⟨w,hw,hc⟩ := h A (G.inv.app g)
  rw [GhostSystem.mat_inv] at hw
  exact ⟨wᵀ, congrArg Matrix.transpose hw, congrArg Matrix.transpose hc⟩

namespace Cable.Pass

def Diagonal (u : Pass a b) (e : E) (H : Fin n → Prop) [DecidablePred H] : Prop :=
  ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A),
    (u.T x e).val = Matrix.diagonal (fun i => if H i then (p : Witt.Laurent p A) else 1)

variable {u : Pass a b} {e : E} {H : Fin n → Prop} [DecidablePred H]

lemma Diagonal.reverse (h : Diagonal u e H) : Diagonal u.dual.symm e H := by
  intro A _ x
  change (u.T x e).valᵀ = _
  rw [h,Matrix.diagonal_transpose]

lemma Diagonal.stripe (h : Diagonal u e H) : Stripe H (a.std e) (u.rel e) := by
  intro A _ x
  refine ⟨Gauge.im e (u.T x),?_,rfl⟩
  change (u.T x e).val.map (algebraMap _ _) = _
  rw [h]
  ext i j : 1
  by_cases e : i = j
  · subst j
    by_cases hi : H i <;> simp [hi]
  · simp [e]

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr] [RelPicAPI p k]

lemma Diagonal.receipt (h : Diagonal u e H) (P : G.Pane H) (ha : Ink (a.system e) P.src) :
    (u.rel e).relPic (a.std e) = -((1:ℚ) ⊗ₜ[ℤ] P.high.line.cls) := by
  obtain ⟨hd, ⟨f⟩⟩ := h.stripe.receipt (a.standard e) P ha
  rw [← hd.near.relPic_neg, hd.relPic, EQC.det_congr f _ P.high.hasRank, P.high.det_cls]

lemma Diagonal.receipt_dual (h : Diagonal u e H) (P : G.Pane H) (hb : Ink (b.system e) P.dst) :
    (u.dual.symm.rel e).relPic (b.dual.std e) = (1:ℚ) ⊗ₜ[ℤ] P.high.line.cls := by
  rw [Diagonal.receipt h.reverse P.mirror hb.dual, P.mirror_high_cls, TensorProduct.tmul_neg, neg_neg]

end Cable.Pass
end

namespace Wall
open Shape _root_.OAI.NumberTheory.Langlands.Witt

lemma Ground.res₁_lower (R : Ground) (A : R.Alg) (x : R.Jet ⊤ A) :
    WittVector.constantCoeff ((R.unjet A) x) =
      R.res₁ A (JetRing.lower le_top x) := by
  obtain ⟨x,rfl⟩ := JetRing.of_surjective x
  rw [Ground.unjet_of]
  simp [Ground.res₁,JetRing.residue_of]

namespace Shape
variable {R : Roster} {S : Shape R}

abbrev receiptMap (S : Shape R) := S.forgetMap (le_top : (1 : ℕ∞) ≤ ⊤)

lemma Lead.ink {n : ℕ} {E : Type} (v : S.Lead n E) (e : E) :
    Ink (v.socket.system e) ((v.coin e).pull S.receiptMap) := by
  intro A _ g
  let x := v.act g.actor
  let z := Gauge.map (R.unjet A) x
  refine ⟨(z e).val,?_,?_⟩
  · change _ = (Gauge.im e (Gauge.laurent z)).val
    rw [Gauge.im_laurent]; rfl
  · change _ = R.redMat e (v.act (Actor.lower le_top g.actor))
    rw [← v.lower]
    exact Matrix.ext (fun i j => R.res₁_lower A _)

variable (S) (i : R.I) (j : (S.profile i).Panel)

lemma edge_diagonal (h : ((S.profile i).step j).down) (e) :
    (S.edgePass i j).Diagonal e (((S.profile i).step j).High e) := by
  intro A _ x
  change (((S.profile i).step j).diag (Laurent.pu ..) e).val = _
  rw [Step.diag, ite_eq_left h]; rfl

lemma edge_diagonal_rev (h : ¬ ((S.profile i).step j).down) (e) :
    (S.edgePass i j).symm.Diagonal e (fun r => ¬ ((S.profile i).step j).High e r) := by
  intro A _ x
  change ((((S.profile i).step j).diag (Laurent.pu ..))⁻¹ e).val = _
  rw [Step.diag, ite_eq_right h, inv_inv]
  change ((S.profile i).step j).rev.shrink (R.p : Laurent R.p A) e = _
  simp [Step.shrink, Step.high_rev]

end Shape
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
