module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PayAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Reed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.StampLoss
public import OAI.NumberTheory.Langlands.Prism.PrismRebase
public import OAI.NumberTheory.Langlands.LMSProduct
public import OAI.NumberTheory.Langlands.Base.Sector

/-!
# Disk assertion for the joint physical package

Conclusion is expressed entirely by a reed bank; no need for users
of the disk API to reason about disk geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith Mixed Meters

section

variable [HaveSun] {B : Base} [B.R.Full] {T : PlaceTower} {s : Spindle B.R}
    {N : Sky finiteKit B.R}

structure Runs (d : Flow B s) (G : GLift N)
    (M : Sky.Screen B N (Physical.script T)) : Prop where
  spindle : s.Valid B.pal Set.univ 1
  flow : d.Good T
  lift : G.Good
  screen : M.Valid Set.univ Physical.rate 1
  joint : Marking.Joint (d.marking T ⊔ M.mark G Physical.stencil)

def plot (G : GLift N) {K : GField} (D E : ALab finiteKit)
    (A : K.G → D →+ E) (i : K.G) :
    Score2 (G.row 1 (D.prod E).lab).bdl.Cut :=
  (markers G).mark (graph D E (A i⁻¹))

def DiskLaw {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (c : ℝ)
    (s : Spindle B.R) (G : GLift N) (M : Sky.Screen B N (Physical.script T)) : Prop :=
  ∀ [EvalRank] ⦃p K m t L D E A⦄, Safe ρ c p K m t L D E A →
    ∀ ⦃w⦄, 0 < w → ∀ (hx : 0 < (s.X w).rank)
      (e : (B.prime p).Eval) {b} (I : FBand b),
      I.len ≤ logPrime p →
        let X := (s.X w).row hx
        let Y := G.row 1 (D.prod E).lab
        let P := (B.prime p).canSpec
        let y : e.Total Y := ⟨seatEval G M e ℓ m t D E⟩
        ∀ Q : Prism Y.bdl.Cut y, (P.prismEval e Y).Rebases Q →
          ReedBank X.bdl Y.bdl (e.system.product X Y) (P.prismEval e X) Q
            (s.slot w K) (plot G D E A) (bandKernel (B.sector p e K)) L I

end

class DiskAPI : Prop where
  disk {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (hρ : Interpolable ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ [HaveSun]
      {B : Base} [B.Regular] [B.R.Full] {T : PlaceTower} {s : Spindle B.R} {d : Flow B s}
      {N : Sky finiteKit B.R} {G : GLift N} {M : Sky.Screen B N (Physical.script T)},
      Runs d G M →
      DiskLaw ρ c s G M

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
