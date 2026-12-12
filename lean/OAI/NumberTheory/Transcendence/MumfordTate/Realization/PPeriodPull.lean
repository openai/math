module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMat
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PPeriodFormula

/-! # Compatibility of p-adic periods with pull and shift -/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Cell.Frames
open Deep Arith.Local

variable [ArtinKit] [Geo.DRComparison] (pp : PP) [pp.Basic]
variable {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
variable {k l : Type} [Field k] [Field l] {u : k →+* l} {s : k →+* ℂ} {t : l →+* ℂ}
  {X : Cell (SchFT k)} {Y : Cell (SchFT l)} {i j d : ℤ}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

variable {v : l →+* Qpbar p} (hv : (pEmbedAlg p ι).comp v = t)

/-- Square criterion for operation matrices B, D into r.
It suffices to match column families after pullback to a fiber. -/
lemma pPeriodC_square {Z : Cell (SchFT (Qpbar p))}
    {g : Along Z Y (Sp.map v)} (hg : g.IsCart)
    (r : Y.Frames t i n) {B : Matrix n m ℚ} {D : Matrix n m l}
    {x : m → Y.HB (Sp.pt t) ℚ i} {y : m → Y.HD i} {P : GL m (BD p)}
    (hx : Expresses B x r.b) (hy : Expresses D y r.d)
    (h : Expresses P.val
      (fun j => 1 ⊗ₜ[ℚ_[p]] g.etLift p i (Geo.hol_pt_comp hv) (x j))
      (fun j => pp.full p Z i (g.pullD i (y j)))) :
    D.map t * (GeneralLinearGroup.map (pEmbed p ι) P).val =
      (r.pPeriodC pp p ι).val * B.map (algebraMap ℚ ℂ) := by
  have e := h.square (r.expresses_pPeriod pp g hv)
    ((hx.mapₛₗ (g.etLift p i (Geo.hol_pt_comp hv))).mapₛₗ
      (IsBC.tensor ℚ_[p] (BD p) (Z.ET p i)).linearMap)
    ((hy.mapₛₗ (g.pullD i)).mapₛₗ (pp.isBC p Z i).linearMap)
    (((r.d.formsBasis.map_bc (hg.isBC_pullD (pEmbedAlg p ι) i)).map_bc
      (pp.isBC ..)).linearIndependent)
  have eb : pEmbed p ι ∘ (algebraMap ℚ_[p] _ ∘ algebraMap ℚ ℚ_[p]) = algebraMap ℚ ℂ :=
    funext (DFunLike.congr_fun (Subsingleton.elim
      ((pEmbed p ι).comp ((algebraMap ℚ_[p] _).comp (algebraMap ℚ ℚ_[p]))) (algebraMap ℚ ℂ)))
  have ed : pEmbed p ι ∘ (algebraMap (Qpbar p) _ ∘ v) = t :=
    funext (DFunLike.congr_fun hv)
  apply_fun (·.map (pEmbed p ι)) at e
  rw [Matrix.map_mul, Matrix.map_mul] at e
  simp only [Matrix.map_map, ed, eb] at e
  exact e.symm

include hv

lemma pPeriodC_along (f : Along Y X (Sp.map u)) (h : t.comp u = s)
    (a : X.Frames s i m) (b : Y.Frames t i n) :
    (f.pullDMat a.d b.d).map t * (a.pPeriodC pp p ι).val =
      (b.pPeriodC pp p ι).val * f.pullMat h a.b b.b := by
  refine pPeriodC_square pp hv (Y.isCart_bc _) b (Expresses.toMatrix ..) (Expresses.basis ..) ?_
  let g := Y.bc (Sp.map v)
  have hu : (pEmbedAlg p ι).comp (v.comp u) = s := by rw [← RingHom.comp_assoc, hv, h]
  have e := a.expresses_pPeriod pp (g.comp' f _ (Sp.map_comp v u).symm) hu
  simp_rw [Along.pullD_comp, Along.etLift_comp' g f _ p i
    (Geo.hol_pt_comp hv) (Geo.hol_pt_comp h)] at e
  exact e

lemma pPeriodC_shift (h : d + j = i)
    (a : (Y.shift d).Frames t i m) (b : Y.Frames t j n) :
    LinearMap.toMatrixOver t a.d b.d (Y.shiftD h).toLinearMap * (a.pPeriodC pp p ι).val =
      (b.pPeriodC pp p ι).val * shiftMat t h a.b b.b := by
  refine pPeriodC_square pp hv (Y.isCart_bc _) b
    (Expresses.toMatrix ..) (Expresses.toMatrix ..) ?_
  let g := Y.bc (Sp.map v)
  let Z := Y.bch (Sp.map v)
  refine ((a.expresses_pPeriod pp (g.shift d) hv).map
    ((Z.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _)).congr ?_ ?_
  · intro r
    rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, Along.shiftETX_etLift]
    rfl
  · intro r
    rw [← pp.full_shift, Along.shiftD_pullD]
    rfl

end OAI.NumberTheory.Transcendence.Cell.Frames
