module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGm
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Gm
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Et
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers

/-! # Étale normalization via Kummer theory -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence Cell MumfordTate Arith.Local

namespace AlgebraicGeometry.Gm

variable {L : Type} [Field L] (ι : qbar →+* L) (p : ℕ) [Fact p.Prime]

abbrev kummerQ : (single (Gm L)).ET p 1 :=
  ((single (Gm L)).etTower p 1).toRat (kummerZ ι p)

lemma pull_kummerQ {L' : Type} [Field L'] (ι' : qbar →+* L') (f : L →+* L') (σ : GQ)
    (w : ∀ x, f (ι x) = ι' (σ x)) :
    ((cycQ p σ).val : ℚ_[p]) • (along f).pullET p 1 (kummerQ ι p) = kummerQ ι' p := by
  rw [kummerQ, Along.pullET, Deep.ATower.Hom.rat_toRat]
  rw [show ((cycQ p σ).val : ℚ_[p]) = algebraMap _ _ (cycQ p σ).val from rfl,
    IsScalarTower.algebraMap_smul, ← map_smul]
  exact congrArg _ (pull_kummerZ ι ι' p f σ w)

variable [IsAlgClosed L] [ArtinKit] (s : (Sp L).pt ℂ)

lemma BET_eq_kummerQ (h : ∀ x, s.toRingHom (ι x) = x) :
    (single (Gm L)).BET s p 1 (hbBasis s ℚ ()) = kummerQ ι p := by
  have e : (single (Gm L)).castB s 1 ℤ ℚ (hbBasis s ℤ ()) = hbBasis s ℚ () :=
    post_hbBasis s (algebraMap ℤ ℚ) ()
  rw [← e, BET_castB, BETZ_eq_kummerZ ι p s (fun n => h _)]

lemma etLift_eq_kummerQ (h : ∀ x, s.toRingHom (ι x) = x)
    {k : Type} [Field k] (u : k →+* L) {t} (w : (Sp.map u).pt s = t) :
    (along u).etLift p 1 w (hbBasis t ℚ ()) = kummerQ ι p := by
  rw [Along.etLift_apply, along_hbBasis, BET_eq_kummerQ ι p s h]

end AlgebraicGeometry.Gm

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate

theorem EtTate.assemblyStep [ArtinKit] : EtTate where
  action {k} _ {s t} p _ hs ht {σ} h := by
    have e := (expresses_etTrans_two (Gm.along hs.lift) (Gm.along ht.lift) p
      hs.pt_lift ht.pt_lift (Gm.along σ.toRingHom) (geom_comp σ h) (Gm.along_comp ..)
      (Gm.hbBasis (Sp.pt s) ℚ) (Gm.hbBasis (Sp.pt t) ℚ)).eq ()
    let j := RingHom.id qbar
    have hj : ∀ x, qbarPt.toRingHom (j x) = x := by
      intro; rw [qbarPt, Sp.toRingHom_pt]; rfl

    rw [Fintype.sum_unique, ← show () = (default : Unit) from rfl] at e
    apply eq_inv_of_mul_eq_one_right
    have hne := ((Gm.hbBasis (Sp.pt t) ℚ).formsBasis.map_bc
      ((Gm.isCart_along ht.lift).isBC_etLift p 1 ht.pt_lift)).linearIndependent.ne_zero ()
    apply smul_left_injective ℚ_[p] hne
    beta_reduce
    rw [mul_smul, ← e, one_smul, Gm.etLift_eq_kummerQ j p qbarPt hj,
      Gm.etLift_eq_kummerQ j p qbarPt hj, Gm.pull_kummerQ j p j _ σ (fun _ => rfl)]

end OAI.NumberTheory.Transcendence.MumfordTate
