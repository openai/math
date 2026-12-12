module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineSharp
public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineReach
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Affine.Suspension
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffinePadding
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineFinal
import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionModel
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineReachOps
import OAI.NumberTheory.Transcendence.Geo.Affine.Jouanolou
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import OAI.NumberTheory.Transcendence.Geo.An.AffSpace

/-! # Weight-sharp reduction

Use affine replacement (Jouanolou). Pad once for positive degree,
then embed the smooth affine in affine space. This realizes the
cohomology inside relative cohomology in degree +1. Suspend at
this smooth center (we can use the same suspension as for the
general top affine reduction, even though the center is not
necessarily a divisor). This costs degree +1 and twist +1, and
yields a single connected smooth affine. Thus the connection
step costs a total of degree +2, twist +1, just like a padding,
so the formal lower weight is preserved. Finish as before,
padding, slicing to top degree and compactifying.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Groups MumfordTate.M

local notation "s" => algebraMap ℚ ℂ
local notation "τ" => GSys.tate s
local notation "σ" => Sp.pt s

variable {n : Type} [DecidableEq n] [Fintype n] {Y : GSys s n}

variable {X A : SchFT ℚ} {i t : ℤ}
variable [HBFinite]

private lemma connect (f : X ⟶ A) [ContractibleSpace (A.pt σ)]
    (hy : Inside Y X i t) (hi : i ≠ 0) :
    Y.Subquotient (((pair f).gsys s (i+1) (finBBasis ..)).tateTwist τ t) := by
  obtain ⟨_,_,_,a,h⟩ := hy
  have := Betti.cohom_subsingleton_contractible (X := A.pt σ) (A := ℚ) hi
  have : Subsingleton ((single A).HB σ ℚ i) := (singleB σ ℚ i A).injective.subsingleton
  let b := ((single X).shift 1).finBBasis s (i+1)
  let e := (single X).shiftB σ ℚ (add_comm 1 i)
  refine h.trans (RSys.Subquotient.tateTwist τ ?_ t)
  refine (RSys.Subquotient.of_epi (isHom_gsys_shift s (add_comm 1 i) b a)
    ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr e.surjective)).trans ?_
  refine subquotient_gsys_mono s (πCone (singleMap f)) b _ ((injective_iff_map_eq_zero _).mpr ?_)
  intro x hx
  have : δB σ ℚ (singleMap f) rfl (e x) = 0 := by
    change -(pullB σ ℚ (i+1) (πCone (singleMap f)) (e.symm (e x))) = 0
    rw [LinearEquiv.symm_apply_apply,hx,neg_zero]
  obtain ⟨z,hz⟩ := (exact_pullS_δS (SFT.anFunctor σ) ℚ (singleMap f) rfl _).mp this
  obtain rfl : z = 0 := Subsingleton.elim (α := (single A).HB σ ℚ i) _ _
  exact e.injective (by rw [← hz,map_zero,map_zero])

variable [KunB]

private lemma suspend (h : SuspensionTransfer) [Smooth X.π] [IsAffine X.X]
    (hy : Inside Y X i t) (hi : i ≠ 0) :
    ∃ d, Hit Y d (i+2) (t+1) := by
  obtain ⟨m,_,f,_⟩ := X.exists_closedImmersion_affSpace
  have := SFT.contractibleSpace_affSpace m σ
  obtain ⟨S,_,_,_⟩ := suspension_of_smooth s f
  obtain ⟨d,hd⟩ := exists_good S.space
  rw [show i+2 = i+1+1 by omega]
  refine ⟨d,_,hd,inside_of_suspension h f S _ _ ?_ (connect f hy hi)⟩
  rw [SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι, f.hom.support_ker,
    f.hom.isClosedEmbedding.isClosed_range.closure_eq]

private lemma step (h : SuspensionTransfer) (pad : Padding) [Smooth X.π]
    [IsQuasiProjective X.π] (hy : Inside Y X i t) (hi : 0 ≤ i) :
    ∃ d, Hit Y d (i+2+2) (t+1+1) := by
  obtain ⟨A,p,q,hs,aff,-,hq⟩ := hasReplacement s X
  have : Smooth A.π := by rw [← p.over]; infer_instance
  have e : (p.an σ).comp q = ContinuousMap.id _ := ContinuousMap.ext hq
  have ha : Inside Y A i t := by
    refine hy.mono p (Function.LeftInverse.injective (g := Betti.pullH ℚ q i) fun x => ?_)
    rw [← Betti.pullH_comp_apply, e, Betti.pullH_id, LinearMap.id_apply]
  obtain ⟨S,⟨_,_,_,_⟩,hp⟩ := pad.hit
  have := SFT.prod_isAffine A S
  exact suspend h (ha.mul hp) (by omega)

private lemma slice_all (wl : WeakLefschetz.Slice) (pad : Padding)
    {d : ℤ} (hy : Hit Y d i t) (hi : 0 < i) : Hit Y i i t := by
  have hd : 0 ≤ d := by
    obtain ⟨_,ha,-⟩ := hy
    exact ha.nonneg
  have aux := (Hit.pad_unit pad (i := i) le_rfl (by omega)).twist (t-i)
  rw [show i+(t-i) = t by omega] at aux
  exact ((hy.sum aux hi.ne').slice wl hi (by omega)).subquot (RSys.subquotient_sum_left ..)

theorem Sharp.assemblyStep :
    Resolution → SuspensionTransfer → WeakLefschetz.Affine →
    WeakLefschetz.Slice → Padding → Sharp := by
  intro _ h aff sl pad X _ _ i n _ _ b a hi ha
  let d : ℤ := 2 + 2*a - i
  let r : ℕ := (d-1).toNat
  obtain ⟨_,hx⟩ := step h pad (.self b) hi
  have hx' := hx.pad pad (j := d-4) (u := d-3-a) (by omega) (by omega)
  obtain ⟨F,hF,van,hin⟩ := pad_to_farm aff pad (slice_all sl pad hx' (by omega))
    r (by omega) (by omega)
  have hin' := hin.twist a
  rw [show d-3-a+1+1+a = (F.r : ℤ) by omega] at hin'
  exact ⟨F,_,finBBasis ..,by unfold Farm.d; omega,van,hin'.basis _⟩

end OAI.NumberTheory.Transcendence.TopAffine
