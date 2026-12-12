module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Artin
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOp

/-! # Étale transports for unit and Artin -/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Cell
open MumfordTate Groups

variable {k : Type} [Field k] {s t : k →+* ℂ}

abbrev unitAlong {l : Type} [Field l] (u : l →+* k) :
    Along (𝟙_ (Cell (SchFT k))) (𝟙_ (Cell (SchFT l))) (Sp.map u) :=
  Along.singleCart (SFT.Cart.base (Sp.map u))

lemma unitAlong_pullMat {l : Type} [Field l] (u : l →+* k)
    {s' : l →+* ℂ} (e : s.comp u = s') :
    (unitAlong u).pullMat e (unitBBasis s') (unitBBasis s) = 1 := by
  ext ⟨⟩ ⟨⟩
  rw [Along.pullMat, LinearMap.toMatrixOver_apply, unitBBasis_apply]
  erw [Along.pullB_unitB, ← unitBBasis_apply s ()]
  simp

variable [ArtinKit] [EmptyNatural] (p : Nat.Primes)

lemma etTransC_unit [Frames.Existence] (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    {σ : GQ} (h : ∀ x, σ (hs.lift x) = ht.lift x) :
    (𝟙_ (Cell (SchFT k))).etTransC p σ (unitBBasis s) (unitBBasis t) = 1 := by
  have : CharZero k := s.charZero
  let s' := algebraMap ℚ ℂ
  have e := etTransC_along p hs ht h (unitAlong (algebraMap ℚ k))
    (Subsingleton.elim ..) (Subsingleton.elim ..)
    (unitBBasis s') (unitBBasis s) (unitBBasis s') (unitBBasis t)
  rw [unitAlong_pullMat, unitAlong_pullMat, Matrix.one_mul, Matrix.mul_one] at e
  rw [← Units.ext e, ← etGauge_gl_rat]
  exact congrArg (fun X => X.T (etGauge _ p σ)) (gsys_unit s' _)

variable (k) [NumberField k] [DecidableEq (k →+* ℂ)] [Geo.Comparison]

lemma etTransC_artin (s : ℚ →+* ℂ) (σ : GalC) (t j) :
    (artin k).etTransC p (galCRes σ) (artinFrames k s).b (artinFrames k s).b
      (σ.toRingHom.comp t) j = if t = j then 1 else 0 := by
  have ht : LandsIn t qbar := .qbar_of_alg
  have ht' : LandsIn (σ.toRingHom.comp t) qbar := .qbar_of_alg
  have h (x) : galCRes σ (ht.lift x) = ht'.lift x :=
    Subtype.ext (galCRes_coe σ _)
  have e := etTransC_along p ht ht' h (artinPt k)
    (Subsingleton.elim ..) (Subsingleton.elim ..)
    (artinFrames k s).b (unitFrames t).b (artinFrames k s).b (unitFrames _).b
  erw [etTransC_unit p ht ht' h, Units.val_one, Matrix.one_mul] at e
  have := congr_fun (congr_fun e ()) j
  simpa [Matrix.mul_apply, artinPt_pullMat] using this

lemma etTrans_artin (s : ℚ →+* ℂ) (σ : GalC) (t j) :
    (artin k).etTrans p (galCRes σ) (artinFrames k s).b (artinFrames k s).b
      (σ.toRingHom.comp t) j = if t = j then 1 else 0 := by
  apply (Arith.Local.stdEmb p).injective
  rw [apply_ite (Arith.Local.stdEmb p), map_one, map_zero]
  exact etTransC_artin k p s σ t j

end OAI.NumberTheory.Transcendence.Cell
