module

public import OAI.NumberTheory.Transcendence.Geo.PD.TopPair
public import OAI.NumberTheory.Transcendence.Geo.PD.CompactPair
public import OAI.NumberTheory.Transcendence.Geo.Betti.PD
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Relative
public import OAI.NumberTheory.Transcendence.Geo.PD.CupPD
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.PD.An

/-! # Poincaré duality in Betti cohomology of cells -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence

open Betti SFT

namespace Cell

variable {S : Scheme.{0}} {D X U : SFT S} (s : S.pt ℂ)
  (R : Type) (b : D ⟶ X) (j : U ⟶ X) (d : ℕ) {i k : ℤ}

section

variable [CommRing R]

/-- Diagonal tensor class. -/
def diagonalB : (single U ⊗ pair b).HB s R (2*d) :=
  (pairRightTop s R (2*d) U b).symm (diagonalClass R (b.an s) (j.an s) d)

/-- Poincaré pairing (ordinary then relative). -/
def dualPairB (h : i+k=2*d) :
    (single U).HB s R i →ₗ[R] (pair b).HB s R k →ₗ[R] R :=
  (dualPair (b.an s) (j.an s) d h).compl₁₂
    (singleB s R i U).toLinearMap (pairB s R k b).toLinearMap

lemma dualPairB_apply (h : i+k=2*d) (x y) :
    dualPairB s R b j d h x y =
      dualPair (b.an s) (j.an s) d h (singleB s R i U x) (pairB s R k b y) := rfl

variable {b j d}

lemma dualPairB_castB [AnRegular] [Poincare] (p : PDPair b j d)
    (A : Type) [CommRing A] [Algebra R A] (h : i+k=2*d) (x y) :
    dualPairB s A b j d h ((single U).castB s i R A x) ((pair b).castB s k R A y) =
      algebraMap R A (dualPairB s R b j d h x y) := by
  rw [dualPairB_apply, singleB_castB, pairB_castB]
  exact (p.compactPair s).dualPair_relPostH h (algebraMap R A) _ _


end

variable [Poincare] [AnRegular] [KunB] [Field R] {b j d}

theorem isInverse_dualPairB (p : PDPair b j d) (h : i+k=2*d) :
    TensorProduct.IsInverse (dualPairB s R b j d h)
      (Cx.sign i • kunπB s R _ _ h (diagonalB s R b j d)) := by
  have e := (kun_compact (U := U.pt s) R (b.an s)
    (X.mvFinite s) (D.mvFinite s)).component_naturality
    (KunB.kunneth s R (single U) (pair b))
    (fun i => (singleB s R i U).symm.toLinearMap)
    (fun k => (pairB s R k b).symm.toLinearMap)
    (pairRightTop s R (2*d) U b).symm.toLinearMap ?_ h
    (diagonalClass R (b.an s) (j.an s) d)
  · change kunπB s R _ _ h (diagonalB s R b j d) = _ at e
    rw [e, ← map_zsmul]
    refine ((p.compactPair s).isInverse R (X.mvFinite s) (D.mvFinite s) h).map _ _
      (singleB s R i U).symm.surjective (pairB s R k b).symm.surjective ?_
    intro x y
    simp [dualPairB_apply]
  · intro i k h x y
    apply (pairRightTop s R (2*d) U b).symm_apply_eq.mpr
    refine ((pairRightTop_crossB s R h _ _).trans ?_).symm
    simp [relExtCupRightH_apply]

end Cell

namespace Betti

theorem CupPD.assemblyStep [Poincare] [AnRegular] : CupPD := by
  intro K _ s X d hp hsm hdim
  let t := Sp.pt s
  have : CompactSpace (X.pt t) := X.π.compactSpace_an t
  have hdim' : Analytic.PureDim (X.pt t) d := fun x => hdim _ ▸ X.π.hasDim_an x
  exact ⟨compactTrace ℂ (X.pt t) d, fun i j e =>
    (isInverse_compact ℂ (X.bettiRegular t) hdim' (X.mvFinite t) e).bijective_right⟩

end Betti

namespace BaseGauge

open Cell

variable {K : Type} [Field K] {s : K →+* ℂ} [HBFinite] (g : BaseGauge s) [KunB]
  {i k n : ℤ}

lemma kunπB_actB {X Y : Cell (SchFT K)} (h : i+k=n) (z) :
    kunπB (Sp.pt s) ℂ X Y h (g.actB (X ⊗ Y) n z) =
      TensorProduct.map (g.actB X i) (g.actB Y k)
        (kunπB (Sp.pt s) ℂ X Y h z) :=
  let a := KunB.kunneth (Sp.pt s) ℂ X Y
  a.component_naturality a (g.actB X) (g.actB Y) (g.actB (X ⊗ Y) n)
    (fun e x y => g.actB_cross e x y) h z

variable [AnRegular] [Poincare] {D X U : SchFT K} {b : D ⟶ X} {j : U ⟶ X} {d : ℕ}

lemma pd_of_diagonalB (p : PDPair b j d) {z : ℂ} (hz : z ≠ 0)
    (he : g.actB _ _ (diagonalB (Sp.pt s) ℂ b j d) =
      z • diagonalB (Sp.pt s) ℂ b j d) (h : i+k=2*d) :
    Bijective (g.actB (single U) i) ∧ Bijective (g.actB (pair b) k) ∧
    ∀ x y, dualPairB (Sp.pt s) ℂ b j d h (g.actB _ _ x) (g.actB _ _ y) =
      z * dualPairB (Sp.pt s) ℂ b j d h x y := by
  let t := Cx.sign i • kunπB _ _ _ _ h (diagonalB (Sp.pt s) ℂ b j d)
  have ht : TensorProduct.map (g.actB _ _) (g.actB _ _) t = z • t := by
    rw [map_zsmul, ← kunπB_actB, he, map_smul, smul_comm]
  have hdu := isInverse_dualPairB (Sp.pt s) ℂ p h
  exact ⟨hdu.bijective_left_of_map_eq_smul hz.isUnit ht,
    hdu.bijective_right_of_map_eq_smul hz.isUnit ht,
    hdu.of_map_eq_smul hz.isUnit ht⟩

end BaseGauge
end OAI.NumberTheory.Transcendence
