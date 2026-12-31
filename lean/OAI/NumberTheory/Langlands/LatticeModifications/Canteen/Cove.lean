module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.HarvestProof
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! # Interpolation on the central atlas -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen

open Langlands
open _root_.CategoryTheory Langlands.AG Space Wall Lintel Twin
attribute [local instance_reducible] Roster.duo

open PrimeSpectrum

lemma split_closed {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime]
    [ZeroCast A p] [PerfectRing A p]
    {C D : Set (PrimeSpectrum A)} (hC : IsClosed C) (hD : IsClosed D)
    {x : A} (h : x ∈ vanishingIdeal (C ∩ D)) :
    ∃ y ∈ vanishingIdeal C, x - y ∈ vanishingIdeal D := by
  let i := vanishingIdeal C ⊔ vanishingIdeal D
  have r : x ∈ i.radical := by
    unfold i
    rwa [← vanishingIdeal_zeroLocus_eq_radical, zeroLocus_sup,
      zeroLocus_vanishingIdeal_eq_closure, zeroLocus_vanishingIdeal_eq_closure,
      hC.closure_eq, hD.closure_eq]
  obtain ⟨n, hn⟩ := r
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt n (Fact.out (p := p.Prime)).one_lt
  let e := pfrobEquiv A p
  have t (a) (m : ℕ) : (e^m) a = a^(p^m) := by
    induction m with
    | zero => rw [pow_zero, pow_zero, pow_one]; rfl
    | succ m ih =>
      rw [pow_succ', pow_succ, pow_mul, ← ih]
      rfl
  have lift {S a} (hs : (e^m) a ∈ vanishingIdeal S) : a ∈ vanishingIdeal S := by
    rw [t, mem_vanishingIdeal] at hs
    exact (mem_vanishingIdeal ..).mpr fun z hz =>
      z.isPrime.mem_of_pow_mem _ (hs z hz)
  have he : (e^m) x ∈ i := by
    rw [t, ← Nat.sub_add_cancel hm.le, pow_add]
    exact i.mul_mem_left _ hn
  obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp he
  obtain ⟨y, rfl⟩ := (e^m).surjective a
  exact ⟨y, lift ha, lift (by rwa [map_sub, ← eq, add_sub_cancel_left])⟩

variable {R : Roster}

lemma cut_affine {A : CommAlgCat R.k} [PerfectRing A R.p] {ι}
    {C D : Set (Spec A).Pt} (hC : IsClosed C) (hD : IsClosed D)
    (a : Spec A ⟶ R.meadow ι) (x : (Spec A) (baseAlg R.k))
    (cap : C ∩ D ⊆ {ratPt x}) (z : a.app x = fun _ => 0) :
    ∃ b : Spec A ⟶ R.meadow ι,
      (∀ y : (Spec A) (baseAlg R.k), ratPt y ∈ C → b.app y = fun _ => 0) ∧
      ∀ y : (Spec A) (baseAlg R.k), ratPt y ∈ D → b.app y = a.app y := by
  let B := baseAlg R.k
  let : PerfectRing B R.p := inferInstanceAs (PerfectRing R.k R.p)
  have eval (f : Spec A ⟶ R.meadow ι) (y : A ⟶ B) (i : ι) :
      core.proj R.p B (f.app y i) =
        y (core.proj R.p A (f.app (𝟙 A) i)) := by
    have h : f.app y i = core.map R.p y (f.app (𝟙 A) i) :=
      congrFun (f.naturality y (𝟙 A)) i
    rw [h]
    exact congrArg (fun t : core R.p A ⟶ B => t (f.app (𝟙 A) i)) (core.map_proj R.p y)
  have p (y : A ⟶ B) (t) : t ∈ (ptSpec A (ratPt (X := Spec A) y)).asIdeal ↔ y t = 0 := by
    erw [ratPt, ptSpec_point]; rfl
  let g := (ptSpec A).symm
  have hit (i) : core.proj R.p A (a.app (𝟙 A) i) ∈ vanishingIdeal (g ⁻¹' C ∩ g ⁻¹' D) := by
    rw [mem_vanishingIdeal]
    intro q h
    obtain rfl : q = ptSpec A (ratPt x) :=
      g.injective ((show _ = ratPt x from cap h).trans ((ptSpec A).symm_apply_apply _).symm)
    erw [p, ← eval, z]
    exact map_zero (core.proj R.p B).hom
  choose w u v using fun i => split_closed R.p (hC.preimage g.continuous)
    (hD.preimage g.continuous) (hit i)
  choose q h using fun i => (ConcreteCategory.bijective_of_isIso (core.proj R.p A)).2 (w i)
  let b := ofPoint (X := R.meadow ι) q
  have hw (i) : core.proj R.p A (b.app (𝟙 A) i) = w i := by
    change core.proj _ _ ((R.meadow ι).map _ q i) = _
    erw [Space.map_id, h]
  have inj := (ConcreteCategory.bijective_of_isIso (core.proj R.p B)).1
  refine ⟨b, fun y hy => funext fun i => inj ?_, fun y hy => funext fun i => inj ?_⟩
  · erw [eval, hw]
    exact ((p _ _).mp ((mem_vanishingIdeal ..).mp (u i) _ (by simpa [g]))).trans
      (map_zero (core.proj R.p B).hom).symm
  · erw [eval, hw, eval]
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (p _ _).mp ((mem_vanishingIdeal ..).mp (v i) _ (by simpa [g]))

open Shape

variable {S : Shape R} {l : ℕ} [NeZero l]

/-- A cove in central-matrix coordinates and drift over the cove.
Drift is zero along the canopy, and agrees with the rung coordinate
on the zero-wing cut. -/
structure Cove (b : Badge S (baseAlg R.k)) (l : ℕ) [NeZero l] where
  U : Space R.k
  mat : U ⟶ S.atlas l
  op : OpenImm mat
  center : U (baseAlg R.k)
  root : mat.app center = b.low l
  drift : U ⟶ R.meadow S.Rung
  calm (y : U (baseAlg R.k)) :
    ratPt (mat.app y) ∈ b.canopy l → drift.app y = fun _ => 0
  move {A} (y : U A) : (wing (b.low l)).app (mat.app y) = (fun _ => 0) →
    drift.app y = (rung (b.low l)).app (mat.app y)

variable [ChartDimAPI R.k] [WingIsolation R] [RoomLaw R] [MeadowQP R.toGround]

lemma cove {b : Badge S (baseAlg R.k)} (o : Orchard (fun _ : Unit => b) l) :
    Nonempty (Cove b l) := by
  obtain ⟨T, ot, t, e⟩ := canopy_narrow o ()
  have q : PerfectQP (S.atlas l) := flightPQP
  have := q.qcSepScheme
  obtain ⟨A, v, f, c, r⟩ := IsScheme.exists_chart_subset ot t
  let mat := ofPoint v
  rw [← range_ptMap_ofPoint] at c r
  have op : OpenImm mat := f
  have u := (q.openImm op).charted
  have := (isPerfect_spec R.p A).mp (u.isPerfect R.p)
  obtain ⟨z, hz⟩ := u.exists_ratPt_lift q.charted c
  let x := b.low l
  let F := mat ≫ wing x
  let o := R.meadowZero (S.Wing l)
  have w := MeadowQP.pqp (G := R.toGround) (S.Wing l)
  have hc := (Basket.closed_canopy b l).preimage (continuous_ptMap mat)
  have hd := (w.charted.isClosed_ratPt ((wing x).app x)).preimage (continuous_ptMap F)
  obtain ⟨g, c, d⟩ := cut_affine hc hd (mat ≫ rung x) z (by
    rintro y ⟨y₁, y₂⟩
    apply op.pt.injective
    rw [ptMap_ratPt, hz]
    apply e _ (r ⟨_, rfl⟩) y₁
    rw [← ptMap_comp, ptMap_ratPt]
    exact y₂) (by rw [Space.comp_app, hz, rung, Space.comp_app, reeds_center]; rfl)
  refine ⟨⟨_, mat, op, z, hz, g, fun y hy =>
    c y (by rw [Set.mem_preimage, ptMap_ratPt]; exact hy), ?_⟩⟩
  have s := pb.isPullback F o
  have src := u.pullback (PerfectQP.pt R.p).charted w.charted s
  have eq : pb.fst F o ≫ g = pb.fst F o ≫ mat ≫ rung x := by
    refine Basket.ext_rat src (MeadowQP.pqp _) _ _ fun y => ?_
    rw [Space.comp_app, Space.comp_app]
    apply d
    rw [Set.mem_preimage, ptMap_ratPt, s.w_app, wing, Space.comp_app, reeds_center]
    exact rfl
  intro A y hy
  obtain ⟨w, rfl, _⟩ := s.exists_app y () hy
  exact congrArg (fun g => Space.Hom.app g w) eq

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
