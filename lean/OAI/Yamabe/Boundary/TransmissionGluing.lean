module
public import OAI.Yamabe.Dirac.SobolevOperators
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Analysis.Fredholm.Index
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import OAI.Yamabe.Manifolds.FramedBundle.NormalJets
public import OAI.Yamabe.Boundary.PoissonRate
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
import OAI.Yamabe.Boundary.TransmissionCut
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.FramedBundle.Potential
import OAI.Yamabe.Dirac.Fredholm
import OAI.Yamabe.Dirac.Covariance
import OAI.Yamabe.Dirac.FirstOrder
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.TorusCap.Bochner.Cylinder
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Elliptic.SobolevOperator
import OAI.Yamabe.Manifolds.Bundle.SobolevSections
import OAI.Yamabe.Manifolds.FramedBundle.BoundaryTrace

namespace OAI

/-!
Apply cut-and-paste formally. Choose a smooth connection on the whole
with zero potential near the seam, and restrict via bundle identifications.
This yields a CompatibleOperators. The input connections differ by compact perturbations
at these Sobolev orders.
-/

noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Boundary.Transmission.TransmissionIndex

open Manifolds Sobolev Dirac Monopole TorusCap.Boundary.Collar
open Set Filter Topology
open scoped Yamabe.NormedInstances

venues L EL
venues R ER
venues X EX

variable
  [DimensionLEFour EL] [CompactSpace L]
  [DimensionLEFour ER] [CompactSpace R]
  [DimensionLEFour EX] [CompactSpace X]
  {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup} {q : Equation X}
  {AL : Connection L SpinGaugeGroup} {AR : Connection R SpinGaugeGroup} {AX : Connection X SpinGaugeGroup}
  {S T : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

variable {σ : E4 →L[ℝ] S →L[ℝ] T}
  {ρ : SpinGaugeGroup →G (S ≃L[ℝ] S)} {τ : SpinGaugeGroup →G (T ≃L[ℝ] T)}

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [DimensionLEFour EX] [CompactSpace X] in
private lemma theta {P : FramedBundle X Tor3 SpinGaugeGroup} {t : Tube X Tor3}
    (h : CollarCompatible t P q) :
    q.solderForm.Regular (P.bundle.push SpinGaugeGroup.rotRep) ⊤ :=
  fun x => h.validEquation.solder x (Set.mem_univ x)

private abbrev D (_hs : EquivariantSymbol SpinGaugeGroup.rotRep ρ τ σ)
    (m : ℕ) (q : Equation X) (P : FramedBundle X Tor3 SpinGaugeGroup) (A : Connection X SpinGaugeGroup) :=
  Elliptic.sobolevOperator m (P.bundle.push ρ) (P.bundle.push τ) (operator σ q.solderForm ρ P.bundle A)

include EX in
omit [MeasurableSpace X] [BorelSpace X] in
private lemma sob_one {m : ℕ} [HighOrder m] {V : VectorBundle X S}
    (hV : V.Regular ⊤) (u : V.SobolevSections m) : V.SmoothSection 1 u :=
  u.property.smoothSection hV (by exact_mod_cast show 1+4 ≤ m by have := high_order m; omega)

section Piece

variable (hs : EquivariantSymbol SpinGaugeGroup.rotRep ρ τ σ) {m : ℕ} [HighOrder m]
  {t : Tube X Tor3} {P : FramedBundle X Tor3 SpinGaugeGroup} {A : Connection X SpinGaugeGroup}
  (h : CollarCompatible t P q) (ha : P.bundle.SmoothConnection ⊤ A)
include h ha

omit [MeasurableSpace X] [BorelSpace X] in
private lemma D_val (u : (P.bundle.push ρ).SobolevSections (m+1)) :
    (D hs m q P A u).val = operator σ q.solderForm ρ P.bundle A u :=
  funext <| (hs.firstOrder h.bundle.regular_bundle (theta h) ha).sobolevOperator_apply
    (h.bundle.regular_bundle.push _) (h.bundle.regular_bundle.push _) u

omit [MeasurableSpace X] [BorelSpace X] in
private lemma D_flat
    {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ z ∈ t.domain, |z.1| ≤ δ → P.potential t A z = 0) :
    Flat (fun i => σ (E4.basis i)) t (P.push ρ) (P.push τ) (D hs m q P A) where
  isLocal u x hu := by
    change (P.bundle.push ρ).SobolevSections (m+1) at u
    refine (congrFun (D_val hs h ha u) x).trans ?_
    unfold operator
    rw [operatorWithin_congr (mem_univ x) (hu.filter_mono nhdsWithin_le_nhds), operatorWithin_zero]
    rfl
  formula := by
    refine ⟨δ,hδ,fun u z hzd hlt => ?_⟩
    change (P.bundle.push ρ).SobolevSections (m+1) at u
    refine (congrArg (fun v => (P.push τ).inTubeFrame t v z) (D_val hs h ha u)).trans ?_
    rw [TorusCap.Bochner.rep_op_flat hs h (sob_one (h.bundle.regular_bundle.push _) u) z hzd
      (hz z hzd hlt.le)]
    have hd : t.domain =ᶠ[𝓝 z] slab t.side := by
      have hm := dom_mem_nhdsWithin_slab t hzd
      rw [mem_nhdsWithin_iff_eventually] at hm
      exact eventuallyEqSet_iff.mpr (hm.mono fun _ hz => ⟨fun h => dom_subset_slab t h, hz⟩)
    rw [diffWithin_congr_set _ hd, Fin.sum_univ_succ]
    simp only [TorusCap.Hexagonal.col_zero, TorusCap.Hexagonal.col_succ]
    rfl

end Piece

omit [MeasurableSpace L] [BorelSpace L] [MeasurableSpace X] [BorelSpace X] in
private lemma D_restrict
    (hs : EquivariantSymbol SpinGaugeGroup.rotRep ρ τ σ) {m : ℕ} [HighOrder m]
    {t : Tube X Tor3} {P : FramedBundle X Tor3 SpinGaugeGroup}
    {t' : Tube L Tor3} {P' : FramedBundle L Tor3 SpinGaugeGroup} {q' : Equation L}
    (h : CollarCompatible t P q) (ha : P.bundle.SmoothConnection ⊤ AX)
    (h' : CollarCompatible t' P' q') (ha' : P'.bundle.SmoothConnection ⊤ AL)
    {f : L → X} (hf : Smooth ⊤ f) (hinv : ∀ y, (diff f y).IsInvertible)
    {u : L → SpinGaugeGroup} (hu : (P.bundle.pull f).SmoothBundleMap P'.bundle ⊤ u)
    (ht : ∀ y v, q'.solderForm y v = SpinGaugeGroup.rotRep (u y) (q.solderForm (f y) (diff f y v)))
    (he : AL = (P.bundle.pull f).gauge P'.bundle u (Connection.pull f AX))
    {s : (P.bundle.push ρ).SobolevSections (m+1)}
    {s' : (P'.bundle.push ρ).SobolevSections (m+1)}
    (hv : s'.val = fun y => ρ (u y) (s (f y))) :
    (D hs m q' P' AL s').val =
      fun y => τ (u y) ((D hs m q P AX s).val (f y)) := by
  rw [D_val hs h' ha', D_val hs h ha, he, hv]
  funext y
  have hus := sob_one (h.bundle.regular_bundle.push _) s
  have hf' : Smooth 1 f := hf.of_le le_top
  apply (hs.operatorWithin_gaugeW (P := P.bundle.pull f) (θ := Solder.pull f q.solderForm) (v := s.val ∘ f)
    (mem_univ y) uniqueDiffOnLeaves_univ (h.bundle.regular_bundle.self _) (h'.bundle.regular_bundle.self _)
    ((hu y).of_le le_top)
    (ContinuousLinearMap.ext (ht y)) (hus.pull hf' y)).trans
  exact congrArg (τ _) <| operatorWithin_pullW (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
    (hf' y) (Eventually.of_forall fun _ => trivial) (hinv y) (hus _)

section Build

omit [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R] [BorelSpace R] [MeasurableSpace X]
    [BorelSpace X] in
private lemma build
    (h : GluingCompatible g b q) (ha : b.whole.bundle.SmoothConnection ⊤ AX)
    {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ z ∈ g.tube.domain, |z.1| ≤ δ → b.whole.potential g.tube AX z = 0)
    (hs : EquivariantSymbol SpinGaugeGroup.rotRep ρ τ σ) (m : ℕ) [HighOrder m] :
    CompatibleOperators g (b.push ρ) (b.push τ) m (fun i => σ (E4.basis i))
      (D hs m q b.whole AX)
      (D hs m (leftEq g b.rotationBundle q) b.left (b.leftConn g AX))
      (D hs m (rightEq g b.rotationBundle q) b.right (b.rightConn g AX)) := by
  have hL := h.bundle.smoothConnection_leftConn h.glue ha
  have hR := h.bundle.smoothConnection_rightConn h.glue ha
  have hV := h.bundle.push ρ
  have hW := h.bundle.push τ
  refine ⟨h.glue, hV, hW, fun s => Prod.ext ?_ ?_, ?_, ?_⟩
  · apply HilbertSections.val_injective
    apply Eq.trans _ (BundleGluing.splitSobolev_fst h.glue hW _).symm
    exact D_restrict hs h.whole ha h.left hL
      h.glue.smooth_left h.glue.invertible_left h.bundle.regular_left_map (leftEq_theta g b.rotationBundle q) rfl
      (BundleGluing.splitSobolev_fst h.glue hV s)
  · apply HilbertSections.val_injective
    apply Eq.trans _ (BundleGluing.splitSobolev_snd h.glue hW _).symm
    exact D_restrict hs h.whole ha h.right hR
      h.glue.smooth_right h.glue.invertible_right h.bundle.regular_right_map (rightEq_theta g b.rotationBundle q) rfl
      (BundleGluing.splitSobolev_snd h.glue hV s)
  · exact D_flat hs h.left hL hδ (fun z hz' hz'' =>
      (h.bundle.potential_leftConn h.glue AX hz').trans
        (hz z (g.leftTube_dom.mp hz').1 hz''))
  · exact D_flat hs h.right hR hδ (fun z hz' hz'' =>
      (h.bundle.potential_rightConn h.glue AX hz').trans
        (hz z (g.rightTube_dom.mp hz').1 hz''))

end Build

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
private lemma cliff {ς : E4 →L[ℝ] T →L[ℝ] S}
    (h : Dirac.Clifford σ ς) :
    CliffordRelation (fun i => σ (E4.basis i)) (fun i => ς (E4.basis i)) := by
  intro i j v
  rw [h.polarize, E4.basis.inner_eq_ite]
  split <;> simp

omit [MeasurableSpace X] [BorelSpace X] in
private lemma compact_lap_sub
    (r : CliffordAction SpinGaugeGroup.rotRep S T) (m : ℕ) [HighOrder m]
    {P : Bundle X SpinGaugeGroup} {θ : Solder X E4}
    (hP : P.Regular ⊤) (ht : θ.Regular (P.push SpinGaugeGroup.rotRep) ⊤)
    {A A' : Connection X SpinGaugeGroup} (ha : P.SmoothConnection ⊤ A) (ha' : P.SmoothConnection ⊤ A') :
    IsCompactOperator ⇑(r.sobolevLaplacian m θ P A - r.sobolevLaplacian m θ P A') :=
  compact_comp_sub
    (r.compact_H_sub (m+1) hP ht ha ha') (r.compact_oppositeSobolev_sub m hP ht ha ha')

variable [Boundaryless X]

omit [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R] [BorelSpace R] [MeasurableSpace X]
    [BorelSpace X] in
public theorem laplace
    (r : CliffordAction SpinGaugeGroup.rotRep S T)
    (m : ℕ) [HighOrder m]
    (h : GluingCompatible g b q)
    (hL : b.left.bundle.SmoothConnection ⊤ AL) (hR : b.right.bundle.SmoothConnection ⊤ AR) :
    let DL := r.sobolevLaplacian m (leftEq g b.rotationBundle q).solderForm b.left.bundle AL
    let DR := r.sobolevLaplacian m (rightEq g b.rotationBundle q).solderForm b.right.bundle AR
    let trL := (b.left.push r.ρ).boundaryTrace g.leftTube (m+2)
    let trR := (b.right.push r.ρ).boundaryTrace g.rightTube (m+2)
    let M := (DL.prodMap DR).prod (trL.prodMap trR)
    M.IsFredholm ∧ M.index = 0 := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between g.tube.width_pos
  obtain ⟨A,ha,hz⟩ := h.bundle.whole.exists_potential_zero h.glue.tube hδ'
  have hpos := build h ha hδ hz r.sym (m+1)
  have hneg := build h ha hδ hz r.sym' m
  have href := hpos.dirichlet hneg (cliff r.cliff)
    (r.lap_fredholm m h.bundle.whole.regular_bundle (theta h.whole) ha)
  exact href.pert (compact_bdry
    (compact_lap_sub r m h.bundle.left.regular_bundle (theta h.left)
      (h.bundle.smoothConnection_leftConn h.glue ha) hL)
    (compact_lap_sub r m h.bundle.right.regular_bundle (theta h.right)
      (h.bundle.smoothConnection_rightConn h.glue ha) hR))

variable {I Z : Type}
  [NormedAddCommGroup I] [NormedSpace ℝ I] [CompleteSpace I]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

omit [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R] [BorelSpace R] [MeasurableSpace X]
    [BorelSpace X] in
public theorem transmission
    (r : CliffordPair SpinGaugeGroup.rotRep S T)
    (m : ℕ) [HighOrder m]
    (h : GluingCompatible g b q)
    (hL : b.left.bundle.SmoothConnection ⊤ AL) (hR : b.right.bundle.SmoothConnection ⊤ AR)
    (hX : b.whole.bundle.SmoothConnection ⊤ AX)
    (B : Trace (m+1) S × Trace (m+1) S →L[ℝ] Z)
    (aL aR : I →L[ℝ] Trace (m+1) S)
    (principal :
      let σhat := bhat (fun i => (-r.ς (E4.basis 0)) ∘L r.σ (E4.basis i.succ)) (m+1)
      let ident := ContinuousLinearMap.id ℝ (Trace (m+1) S)
      IsCompactOperator ((ident + σhat) ∘L aL) ∧
      IsCompactOperator ((ident - σhat) ∘L aR))
    (jump : (aL - aR).IsFredholm)
    (test : (B ∘L aL.prod aR).IsFredholm) :
    let DL := r.sobolevOperator m (leftEq g b.rotationBundle q).solderForm b.left.bundle AL
    let DR := r.sobolevOperator m (rightEq g b.rotationBundle q).solderForm b.right.bundle AR
    let DX := r.sobolevOperator m q.solderForm b.whole.bundle AX
    let trL := (b.left.push r.ρ).boundaryTrace g.leftTube (m+1)
    let trR := (b.right.push r.ρ).boundaryTrace g.rightTube (m+1)
    let M := (DL.prodMap DR).prod (B ∘L trL.prodMap trR)
    M.IsFredholm ∧
      M.index = DX.index + (B ∘L aL.prod aR).index - (aL - aR).index := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between g.tube.width_pos
  obtain ⟨A,ha,hz⟩ := h.bundle.whole.exists_potential_zero h.glue.tube hδ'
  have hpos := build h ha hδ hz r.sym m
  have href := hpos.transmission (cliff r.cliff) (cliff r.cliff')
    ⟨r.fredholm m h.bundle.whole.regular_bundle (theta h.whole) ha,
     r.index_congr m h.bundle.whole.regular_bundle (theta h.whole) ha hX⟩
    B aL aR principal ⟨jump,rfl⟩ ⟨test,rfl⟩
  exact href.pert (compact_bdry
    (r.compact_H_sub m h.bundle.left.regular_bundle (theta h.left)
      (h.bundle.smoothConnection_leftConn h.glue ha) hL)
    (r.compact_H_sub m h.bundle.right.regular_bundle (theta h.right)
      (h.bundle.smoothConnection_rightConn h.glue ha) hR))

end Yamabe.Boundary.Transmission.TransmissionIndex

end

end OAI
