module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc.Pool
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.JetAPI

/-!
# Matrix atlas of a meromorphic family
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

variable {R : Roster} (S : Shape R) {F : FieldOver R.toGround} (Q : Osc F) (m : ℕ∞)

def castJet : S.atlas m Q.pool ≃ S.Matrices (Q.MerJet m) :=
  Equiv.ofBijective S.snapshot S.snapshot_bijective

variable {Q}

/-- Finite atlas projection. -/
def pod (x : S.Matrices Q.WB) : S.atlas m Q.pool :=
  (S.castJet Q m).symm (x.merJet m)

@[simp] lemma castJet_pod (x : S.Matrices Q.WB) :
    S.castJet Q m (S.pod m x) = x.merJet m :=
  (S.castJet Q m).apply_symm_apply _

variable {Q' : Osc F} (f : Osc.Hom Q Q')

lemma castJet_map (u : S.atlas m Q.pool) :
    S.castJet Q' m ((S.atlas m).map f.poolMap u) =
      Matrices.map (f.merJet m) (S.castJet Q m u) :=
  S.snapshot_map _ u

lemma map_pod (x : S.Matrices Q.WB) :
    (S.atlas m).map f.poolMap (S.pod m x) = S.pod m (Matrices.map f.wb x) := by
  apply (S.castJet Q' m).injective
  rw [castJet_map,castJet_pod,castJet_pod,Matrices.merJet_map]

variable {m} {n : ℕ∞} {ℓ : ℕ}

lemma castJet_forget (h : n ≤ m) (u : S.atlas m Q.pool) :
    S.castJet Q n ((S.forget h).app u) =
      Matrices.map (JetRing.lower h) (S.castJet Q m u) :=
  S.snapshot_forget h u


lemma forget_pod (h : n ≤ m) (x : S.Matrices Q.WB) :
    (S.forget h).app (S.pod m x) = S.pod n x := by
  apply (S.castJet Q n).injective
  rw [castJet_forget,castJet_pod,castJet_pod]
  exact congrArg (fun g => Matrices.map g x)
    (show (JetRing.lower h).comp (Q.toMerJet m) = Q.toMerJet n from
      RingHom.ext fun _ => JetRing.lower_of h _)

lemma pixel_castJet (i : S.camera ℓ) (u : S.atlas ℓ Q.pool) :
    S.pixel i u = ((S.castJet Q ℓ u).eye i.1 i.2.1).coeff _ (ENat.natCast_lt_natCast.mpr i.2.2.2) := rfl

lemma pixel_pod (i : S.camera ℓ) (x : S.Matrices Q.WB) :
    S.pixel i (S.pod ℓ x) = (Witt.WB.witt (x.eye i.1 i.2.1)).coeff i.2.2 := by
  rw [pixel_castJet,castJet_pod,Matrices.merJet,Matrices.eye_map]
  exact JetRing.coeff_of ..

lemma pod_eq_iff {u : S.atlas m Q.pool} {x : S.Matrices Q.WB} :
    S.pod m x = u ↔ x.merJet m = S.castJet Q m u := by
  rw [← castJet_pod,Equiv.apply_eq_iff_eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
