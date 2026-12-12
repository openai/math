module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PPeriod
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Comparison

/-!
# p-adic period formulas

The matrix over BD expresses the comparison in terms of the
pulled-back frames. We give both one-step and two-step (via qbar)
versions. In the latter formula the choice pEmbed (used for a convenient
definition of pPeriod) no longer appears.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Cell.Frames
open MumfordTate Deep Arith.Local

variable [ArtinKit] [Geo.DRComparison]
variable {k : Type} [Field k] {X : Cell (SchFT k)} {s : k →+* ℂ}
  {i : ℤ} {n : Type} [DecidableEq n] [Fintype n] (r : X.Frames s i n)
  (pp : PP) [pp.Basic] {p : ℕ} [Fact p.Prime]

lemma expresses_pPeriod {Y : Cell (SchFT (Qpbar p))} {u : k →+* Qpbar p}
    (f : Along Y X (Sp.map u)) {ι : qbar →+* Qpbar p} (hu : (pEmbedAlg p ι).comp u = s) :
    Expresses (r.pPeriod pp p ι).val
      (fun j => 1 ⊗ₜ[ℚ_[p]] f.etLift p i (Geo.hol_pt_comp hu) (r.b j))
      (fun j => pp.full p Y i (f.pullD i (r.d j))) := by
  have e := pp.expresses_period
    (r.d.formsBasis.map_bc (X.isBC_bcD (pEmbedAlg p ι) u i))
    (r.b.formsBasis.map_bc ((X.isCart_bc _).isBC_etLift p i (Geo.hol_pt_comp hu)))
  rw [pPeriod_def _ _ _ _ hu, ← f.bc_fac]
  refine (e.map ((pullETX (SFT.forget _) p i f.hom).baseChange _)).congr ?_ ?_
  · intro j; rw [LinearMap.baseChange_tmul, Along.etLift_lcomp]
  · intro j; rw [Along.pullD_lcomp, pp.full_pull]

lemma pPeriod_along {Y : Cell (SchFT (Qpbar p))} {u : k →+* Qpbar p}
    {f : Along Y X (Sp.map u)} (hf : f.IsCart)
    {ι : qbar →+* Qpbar p} (hu : (pEmbedAlg p ι).comp u = s) :
    r.pPeriod pp p ι = pp.period
      (fun j => f.pullD i (r.d j))
      (fun j => f.etLift p i (Geo.hol_pt_comp hu) (r.b j)) := by
  rw [PP.period]
  exact ((r.expresses_pPeriod pp f hu).glBetween_eq
    ((r.d.formsBasis.map_bc (hf.isBC_pullD (pEmbedAlg p ι) i)).map_bc (pp.isBC ..))).symm

section

variable {Y : Cell (SchFT qbar)} {Z : Cell (SchFT (Qpbar p))}
  {u : k →+* qbar} {ι : qbar →+* Qpbar p}

lemma expresses_pPeriod_comp {v : qbar →+* Qpbar p} {t : qbar →+* ℂ}
    (f : Along Y X (Sp.map u)) (g : Along Z Y (Sp.map v))
    (hu : t.comp u = s) (hv : (pEmbedAlg p ι).comp v = t) :
    Expresses (r.pPeriod pp p ι).val
      (fun j => 1 ⊗ₜ[ℚ_[p]] g.pullET p i (f.etLift p i (Geo.hol_pt_comp hu) (r.b j)))
      (fun j => pp.full p Z i (g.pullD i (f.pullD i (r.d j)))) := by
  simp_rw [Along.pullET_etLift g f (Sp.map_comp v u).symm p i (Geo.hol_pt_comp hv),
    ← Along.pullD_comp]
  exact r.expresses_pPeriod pp _ (by rw [← RingHom.comp_assoc, hv, hu])

/-- Computation through a qbar fiber. -/
lemma pPeriod_via_qbar {f : Along Y X (Sp.map u)} {g : Along Z Y (Sp.map ι)}
    (hf : f.IsCart) (hg : g.IsCart) (hu : (algebraMap qbar ℂ).comp u = s) :
    r.pPeriod pp p ι = pp.period
      (fun j => g.pullD i (f.pullD i (r.d j)))
      (fun j => g.pullET p i (f.etLift p i (Geo.hol_pt_comp hu) (r.b j))) := by
  rw [PP.period]
  have hd := (r.d.formsBasis.map_bc (hf.isBC_pullD (algebraMap qbar ℂ) i)).map_bc
    (hg.isBC_pullD (pEmbedAlg p ι) i)
  exact ((r.expresses_pPeriod_comp pp f g hu (RingHom.ext (pEmbedAlg_ι p ι))).glBetween_eq
    (hd.map_bc (pp.isBC ..))).symm

end

/-! ## Galois covariance -/

/-- Global Galois transport. -/
lemma pPeriod_conjugate {s' : k →+* ℂ} (hs : LandsIn s qbar) (hs' : LandsIn s' qbar)
    (r' : X.Frames s' i n) (he : r.d = r'.d)
    (ι : qbar →+* Qpbar p)
    {σ : GQ} (h : ∀ a, σ (hs.lift a) = hs'.lift a) :
    r.pPeriod pp p (ι.comp σ.toRingHom) =
      r'.pPeriod pp p ι *
        GeneralLinearGroup.map (algebraMap ℚ_[p] _) (X.etTrans p σ r.b r'.b) := by
  let ι' := ι.comp σ.toRingHom
  let Y := X.bch (Sp.map hs'.lift)
  let Z := Y.bch (Sp.map ι)
  let f := X.bc (Sp.map hs'.lift)
  let g := Y.bc (Sp.map ι)
  let t := (algebraMap qbar ℂ).comp (σ⁻¹).toRingHom
  have hv : (pEmbedAlg p ι').comp ι = t := by
    ext x
    exact ((congrArg (pEmbedAlg p ι') (congrArg ι (σ.apply_symm_apply x)).symm).trans
      (pEmbedAlg_ι p ι' _))
  have hu : t.comp hs'.lift = s := RingHom.ext fun x =>
    congrArg (algebraMap qbar ℂ) ((congrArg σ.symm (h x).symm).trans (σ.symm_apply_apply _))
  have E := r.expresses_pPeriod_comp pp f g hu hv
  have E' := r'.expresses_pPeriod_comp pp f g hs'.comp_lift (RingHom.ext (pEmbedAlg_ι p ι))
  rw [he] at E
  have T := ((f.expresses_etTrans p (qbarPtAt_lift hs hs' h) hs'.pt_lift r.b r'.b).map
    (g.pullET p i)).mapₛₗ (IsBC.tensor ℚ_[p] (BD p) (Z.ET p i)).linearMap
  have hb := ((r'.d.formsBasis.map_bc (X.isBC_bcD t hs'.lift i)).map_bc
    (Y.isBC_bcD (pEmbedAlg p ι) ι i)).map_bc (pp.isBC ..)
  exact Units.ext (E.unique (T.trans E') hb.linearIndependent)

/-- Local Galois covariance. -/
lemma pPeriod_post (hs : LandsIn s qbar)
    (ι : qbar →+* Qpbar p) (σ : GQp p) :
    r.pPeriod pp p (σ.toRingHom.comp ι) =
      GeneralLinearGroup.map (BD.act σ).toRingHom (r.pPeriod pp p ι) := by
  let Y := X.bch (Sp.map hs.lift)
  let Z := Y.bch (Sp.map ι)
  let Z' := Z.bch (Sp.map σ.toRingHom)
  let f := X.bc (Sp.map hs.lift)
  let g := Y.bc (Sp.map ι)
  let h := Z.bc (Sp.map σ.toRingHom)
  let ι' := σ.toRingHom.comp ι
  have E := r.expresses_pPeriod_comp pp f g hs.comp_lift (RingHom.ext (pEmbedAlg_ι p ι))
  have E' := r.expresses_pPeriod_comp pp f (h.comp' g _ (Sp.map_comp σ.toRingHom ι).symm)
    hs.comp_lift (RingHom.ext (pEmbedAlg_ι p ι'))
  have hb := (((r.d.formsBasis.map_bc (X.isBC_bcD (algebraMap qbar ℂ) hs.lift i)).map_bc
    (Y.isBC_bcD (pEmbedAlg p ι) ι i)).map_bc (Z.isBC_bcD (pEmbedAlg p ι') σ.toRingHom i)).map_bc
    (pp.isBC ..)
  simp_rw [Along.pullD_comp] at E'
  refine Units.ext (E'.unique ?_ hb.linearIndependent)
  refine ((E.map ((h.pullET p i).baseChange (BD p))).mapₛₗ
    (isBC_tensorCoeff (M := Z'.ET p i) (BD.act σ).toAlgHom).linearMap).congr ?_ ?_
  · intro j
    erw [LinearMap.baseChange_tmul, IsBC.linearMap_apply, tensorCoeff_tmul, map_one]
    simp only [Along.pullET, Along.pullEtTower_comp', ATower.Hom.comp_rat]
    rfl
  · intro j
    exact (pp.full_along σ h _).symm

end OAI.NumberTheory.Transcendence.Cell.Frames
