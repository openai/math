module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.PPDenom
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PPeriod
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Comparison

/-! # Denominator estimates in comparison frames

Applying the dual lattice test in integral coordinates.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module Matrix
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence

namespace Cell.Along.IsCart

variable [ArtinKit]

lemma etLift_integral {S : Scheme.{0}} {s : S.pt ℂ} {X : Cell (SFT S)}
    {L : Type} [Field L] [IsAlgClosed L]
    {t : (Sp L).pt ℂ} {Y : Cell (SchFT L)} {u : Sp L ⟶ S} {f : Along Y X u}
    (hf : f.IsCart) (p : ℕ) [Fact p.Prime] (i : ℤ) (h : u.pt t = s)
    {n : Type} {b : Basis n ℚ (X.HB s ℚ i)}
    (hb : X.IntegralBasis s i b) (c : Basis n ℚ_[p] (Y.ET p i))
    (hc : ∀ j, c j = f.etLift p i h (b j)) :
    OAI.NumberTheory.Transcendence.IntegralBasis (Y.etTower p i).toRat c := by
  refine hb.transport
    (Y.BETZ t p i ∘ f.pullB ℤ i h)
    ((Y.BET t p i ∘ₗ f.pullB ℚ i h).restrictScalars ℤ) ?_ ?_ hc
  · intro x
    change _ = Y.BET t p i (f.pullB ℚ i h (X.castB _ _ _ _ x))
    rw [castB_apply, ← f.postS_pullB]
    exact (Y.BET_castB ..).symm
  · rw [Set.range_comp, (hf.bijective_pullB ℤ i h).surjective.range_eq, Set.image_univ]
    exact (Y.isBaseChange_BETZ t p i).isBC.span_range

end Cell.Along.IsCart

namespace Deep.PP

open Arith.Local

variable {pp : PP} [pp.Basic] {p : ℕ} [Fact p.Prime] {X : Cell (SchFT (Qpbar p))}
  {i : ℤ} {n : Type} [Fintype n] [DecidableEq n]

lemma IsDenomHere.period {d : n → X.HD i} {j} {r N : ℕ}
    (h : pp.IsDenomHere (d j) r N) (hd : FormsBasis (Qpbar p) d)
    (b : Basis n ℚ_[p] (X.ET p i))
    (hb : IntegralBasis (X.etTower p i).toRat b)
    (k : n) :
    N • (pp.period d b)⁻¹.val k j ∈ BD.jetInt p r := by
  let f : Dual ℚ_[p] (X.ET p i) := b.coord k
  have hlin (z : X.ETZ p i) : ‖f (1 ⊗ₜ[ℤ_[p]] z)‖ ≤ 1 := by
    change ‖b.repr ((X.etTower p i).toRat z) k‖ ≤ 1
    rw [← hb.coords_apply]
    exact PadicInt.norm_le_one _
  specialize h f hlin
  rw [(pp.expresses_period_inv hd b.formsBasis).eq j] at h
  simpa [Dual.baseChange_apply_tmul, f, Basis.repr_self, Finsupp.single_apply,
    ite_smul] using h

end Deep.PP

namespace Cell.Frames

open Deep Arith.Local

variable [ArtinKit] [Geo.DRComparison]

lemma pPeriod_denom
    {X : Cell (SchFT ℚ)} {i : ℤ} {n : Type} [Fintype n] [DecidableEq n]
    (f : X.Frames (algebraMap ℚ ℂ) i n) (hb : X.IntegralBasis _ _ f.b)
    {pp : PP} [pp.Basic] {r N : ℕ} {j : n} (h : pp.IsDenom (f.d j) r N)
    (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p) (k : n) :
    N • (f.pPeriod pp p ι)⁻¹.val k j ∈ BD.jetInt p r := by
  let u := algebraMap ℚ (Qpbar p)
  have hu : (pEmbedAlg p ι).comp u = algebraMap ℚ ℂ := Subsingleton.elim ..
  have B := f.b.formsBasis.map_bc
    ((X.isCart_bc _).isBC_etLift p i (Geo.hol_pt_comp hu))
  rw [pPeriod_def _ _ _ _ hu, ← B.coe_basis]
  exact (h p u).period (f.d.formsBasis.map_bc (X.isBC_bcD (pEmbedAlg p ι) u i)) _
    ((X.isCart_bc _).etLift_integral _ _ _ hb _ (congrFun B.coe_basis)) k

end Cell.Frames
end OAI.NumberTheory.Transcendence
