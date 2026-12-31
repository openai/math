module

public import OAI.NumberTheory.Langlands.LatticeModifications.Relative

/-!
# Change of frame for recorded keys
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch

open Set _root_.CategoryTheory AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [ZeroCast k p] [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
  {σ : E ≃ E} {w : List (Step n E)}
  {a : ℕ} {t l s : ℕ∞} (r : MarkRange w a t l) (H : uAtlas.Room w l s)
  {A : CommAlgCat.{0} k}
  (e : (uAtlas.action p k σ H).gd.arr A)
  {L : latSpace p k n E A} {x y : ghostGauge p k n E A}

/-- Gauged page key (with inverse convention as for the full marker). -/
abbrev keyOf (t : ℕ∞) (x : ghostGauge p k n E A) :=
  ofGauge t (latSpace.std _ _ _ _) x⁻¹

abbrev stemKey (z : piece p k σ w a t l A) := (key ..).app z.val.1

lemma key_fwd (he : e.val.1 = ofGauge s L (y⁻¹ * x))
    {z : piece p k σ w a t l A} (hz : stemKey z = keyOf t x) (h) :
    stemKey ((pieceRel p k σ r H).act e z h) = keyOf t y := by
  have f (j : isoJet p k n E s A) (hj : j = ofGauge s L (y⁻¹ * x))
      (i : isoJet p k n E t A) (hi : i = keyOf t x) (gi) :
      castAfter i j gi = keyOf t y := by
    subst j i
    unfold keyOf
    rw [castAfter_ofGauge, mul_inv_cancel_right]
  exact f _ he _ hz _

lemma key_iff (he : e.val.1 = ofGauge s L (y⁻¹ * x))
    (z : piece p k σ w a t l A) (h) :
    stemKey ((pieceRel p k σ r H).act e z h) = keyOf t y ↔ stemKey z = keyOf t x := by
  refine ⟨fun g => ?_, fun hz => key_fwd r H e he hz h⟩
  let G := (uAtlas.action p k σ H).gd
  have k : ∃ M, (G.inv.app e).val.1 = ofGauge s M (x⁻¹ * y) := by
    change ∃ M, (reverse ..).app e.val.1 = _
    rw [he, reverse_ofGauge, mul_inv_rev, inv_inv]
    exact ⟨_,rfl⟩
  obtain ⟨M,k⟩ := k
  have a := key_fwd r H (G.inv.app e) k g (by rw [GD.Action.app_act]; simp [G])
  rwa [GD.Action.inv_act] at a

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
