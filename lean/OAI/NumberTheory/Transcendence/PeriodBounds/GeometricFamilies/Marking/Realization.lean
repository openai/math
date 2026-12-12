module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Comparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Transport
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.TransportProof
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Geo.Betti.IntegralGL
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-!
# Marking in geometric realizations

Uses/adapts this project throughout.
In particular adapting the flag constructions and IteratedPeriods.FlatBettiFrames,
Altitude.Traverse; cf. OAI.NumberTheory.Transcendence.MumfordTate.M.WalkBasis.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Module
open scoped unitInterval
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open MarkedSystems Cell OAI.NumberTheory.Transcendence.IteratedPeriods MetricVelocity

namespace MarkingsProof

lemma solid [Betti.StiffGeometry] {A : Type} [CommRing A]
    {X : Cell (SchFT A)} (hX : Compatible X) : Etale.BettiStiff X := by
  obtain ⟨D, ⟨e⟩⟩ := hX
  refine Stiff.of_iso (stiff_of_rigid fun j => ?_) e.symm
  change ((SFT.anOver _).obj (D.X j).U).Rigid _
  exact SFT.rigid_of_sncAt _ (D.X j).j
    (fun _ _ => (D.X j).snc.sncAt _) (fun p => ∀ i, ¬ p i) (D.X j).range

lemma sound [Etale.CohomologyTheory] (H : Hall) {X : Cell (SchFT H.A)}
    (hX : Etale.BettiStiff X) : Etale.CompatibleCohomology X := by
  -- As in AureoleProof
  have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ H.E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ H.E := .mk
  have : Algebra.Smooth ℚ H.A := .comp ℚ H.E H.A
  exact Etale.CohomologyTheory.sound X hX

variable {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {i : ℤ}
  (hX : Etale.BettiStiff X) (m : Marking H n X i)

local notation "L" => H.seat.comp H.loc

lemma move {s t : H.Mark} (q : Path.Homotopic.Quotient s t) (j : n) :
    hX.tr ℚ i (q.map L) (m.b s j) = m.b t j := by
  rw [Stiff.tr_map]
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  obtain ⟨x,hx⟩ := m.flat q.toContinuousMap j
  have eq u v (e : q u = v) :
      X.evB ℚ i ((L).comp q.toContinuousMap) u (congrArg L e) x =
        m.b v j := by subst v; exact hx u
  rw [← eq _ _ q.source, ← eq _ _ q.target]
  exact (hX.comp L).tr_path ℚ i q x

include hX in
lemma through (s : H.Mark) (b : Basis n ℚ (X.HB (L s) ℚ i)) :
    ∃! m : Marking H n X i, m.b s = b := by
  have g : X.Stiff (SFT.anOver _) L := hX.comp L
  let q t : Path.Homotopic.Quotient s t := .mk (PathConnectedSpace.somePath _ _)
  refine ⟨⟨fun t => b.map (g.tr ℚ i (q t)), ?_⟩, ?_, ?_⟩
  · intro a j
    obtain ⟨x,hx⟩ := (g.bijective ℚ i a 0 (.interval _) rfl).2 (g.tr ℚ i (q (a 0)) (b j))
    refine ⟨x, fun t => ?_⟩
    have := (Betti.Collapses.interval 0).contractibleSpace
    let p : Path.Homotopic.Quotient 0 t := .mk (PathConnectedSpace.somePath _ _)
    erw [Basis.map_apply, Subsingleton.elim (q (a t)) ((q (a 0)).trans (p.map a)),
      Stiff.tr_trans_apply, ← hx]
    exact (g.tr_map_ev ℚ i a p x).symm
  · change b.map (g.tr ℚ i (q s)) = _
    ext j
    erw [Basis.map_apply, Subsingleton.elim (q s) (.refl _), Stiff.tr_refl]
    rfl
  · rintro m hm
    have : Function.Injective (Marking.b (H := H) (X := X) (n := n) (i := i)) := by
      rintro ⟨_,_⟩ ⟨_,_⟩ h
      cases h; rfl
    refine this ?_
    ext t j
    erw [Basis.map_apply, ← move hX m (q t), Stiff.tr_map, hm]
    rfl

lemma pull {J : Hall} {Y : Cell (SchFT J.A)}
    (f : Pass J H) (u : Cell.Along Y X (Sp.map f.ψ)) (hu : u.IsCart) :
    ∃ l : Marking J n Y i, m.PullsTo l f u := by
  have e := fun s => f.seatOfEq (f.loc_lift s).symm
  let b s := (m.b _).map (hu.pullBEquiv ℚ i (e s))
  have hb s j : b s j = u.pullB ℚ i (e s) (m.b _ j) := Basis.map_apply (m.b _) (hu.pullBEquiv ℚ i (e s)) j
  refine ⟨⟨b, ?_⟩, fun s j => (hb s j).symm⟩
  intro a j
  obtain ⟨z,hz⟩ := m.flat (f.lift.comp a) j
  have ee : ∀ t, (Sp.map f.ψ).pt (((J.seat.comp J.loc).comp a) t) = ((L).comp (f.lift.comp a)) t :=
    fun t => e (a t)
  refine ⟨u.probePull ℚ i ee z, fun t => ?_⟩
  exact (u.evB_probePull ℚ i ee t rfl rfl (e (a t)) z).trans
    ((congrArg (u.pullB ℚ i (e (a t))) (hz t)).trans (hb _ j).symm)

include hX in
lemma integral_basis (s : H.Mark) (hs : X.IntegralBasis _ i (m.b s)) : m.Lattice := by
  intro t
  let q : Path.Homotopic.Quotient s t := .mk (PathConnectedSpace.somePath _ _)
  let u : X.HB (H.seat (H.loc s)) ℤ i ≃ₗ[ℤ] X.HB (H.seat (H.loc t)) ℤ i := hX.tr ℤ i (q.map L)
  let v : X.HB (H.seat (H.loc s)) ℚ i ≃ₗ[ℚ] X.HB (H.seat (H.loc t)) ℚ i := hX.tr ℚ i (q.map L)
  have : IsScalarTower ℤ ℤ (X.HB (H.seat (H.loc t)) ℚ i) := ⟨fun a b x => mul_smul a b x⟩
  refine hs.transport (S := ℤ) (W := X.HB (H.seat (H.loc t)) ℚ i) u (v.toLinearMap.restrictScalars ℤ)
    (hX.postS_tr ℤ i (algebraMap ℤ ℚ).toAddMonoidHom (q.map L)) ?_ (fun j => (move hX m q j).symm)
  rw [u.surjective.range_eq, Submodule.span_univ]

include hX in
lemma lattice_of (a : Basis n ℚ (X.HB (L H.zero) ℚ i)) (ha : X.IntegralBasis _ i a) :
    ∃ l : Marking H n X i, l.Lattice := by
  obtain ⟨l,rfl⟩ := (through hX H.zero a).exists
  exact ⟨l, integral_basis hX l H.zero ha⟩

variable [DecidableEq n] [Fintype n]
  (p : ℕ) [Fact p.Prime]

section
variable {x y : H.Pt} (e : x = y)
  (a : Basis n ℚ (X.HB (H.seat x) ℚ i))
  (b : Basis n ℚ (X.HB (H.seat y) ℚ i))

def shift : GL n ℚ :=
  LinearEquiv.toGL a b (by subst y; exact .refl ..)

lemma expresses : Expresses (shift e a b).val (Marking.remark e ∘ a) b := by
  subst y
  rw [shift, LinearEquiv.val_toGL]
  exact Expresses.toMatrix ..

lemma whole (ha : X.IntegralBasis _ _ a) (hb : X.IntegralBasis _ _ b) :
    ∃ g : GL n ℤ, GeneralLinearGroup.map (algebraMap ℤ ℚ) g = shift e a b := by
  subst y
  exact ha.exists_GL hb id Function.surjective_id _ (fun _ => rfl)

lemma dock [Rules] [ArtinKit] (h : Etale.LisseCohomology X) :
    stroke h p i a b (H.dock e) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (shift e a b) := by
  subst y
  rw [Hall.dock_rfl]
  refine ((Rules.reads ..).mp (fun l r => ?_)).symm
  exact ((expresses rfl a b).mapₛₗ (r.arrow.etLift p i (pt_idC _))).congr_left
    (fun j => (struck_refl h p i a l r j).symm)
end

lemma turn [Rules] [ArtinKit] (h : Etale.CompatibleCohomology X)
    (s t : H.Mark) (q : Path.Homotopic.Quotient s t) :
    stroke h.toLisseCohomology p i (m.b s) (m.b t) (H.sail (q.map H.loc)) = 1 := by
  have e : H.sail (q.map H.loc) = Arch.path (.id _) (q.map L) :=
    (Arch.path_map H.loc H.seat q).trans (Arch.path_map L (.id _) q).symm
  rw [e]
  refine ((Rules.reads ..).mp (fun l r => (Expresses.one _).congr_left fun j => ?_)).symm
  exact ((h.transportTower_etLift p i l r (q.map L) (m.b s j)).trans
    (congrArg _ (move h.solid m q j))).symm

variable {p} {m} {R : ArithmeticSystem p H n}

lemma change_shift (h : m.DefinesArithmeticTransport R) (s t : H.Mark) (e : H.loc s = H.loc t) :
    shift e (m.b s) (m.b t) = R.shift s t e :=
  Units.ext ((expresses ..).unique ⟨h.shift s t e⟩ (m.b t).linearIndependent)

lemma integral [Rules] (h : m.DefinesArithmeticTransport R) (hl : m.Lattice) : R.Integral ∧ R.BettiIntegral := by
  constructor
  · intro s t r
    rw [← h.stroke_tr]
    exact Rules.integral h.ready p i _ _ (hl _) (hl _) r
  · intro s t e
    rw [← change_shift h]
    exact whole e _ _ (hl _) (hl _)

variable (m) (p) in
lemma rod [Rules] [ArtinKit] (h : Etale.CompatibleCohomology X) : ∃! R : ArithmeticSystem p H n, m.DefinesArithmeticTransport R := by
  refine ⟨{
    tr := fun s t => stroke h.toLisseCohomology p i (m.b s) (m.b t)
    shift := fun s t e => shift e (m.b s) (m.b t)
    continuous_tr := fun _ _ => Rules.continuous ..
    tr_trans := fun _ _ _ _ _ => Rules.trans ..
    tr_sail := turn m p h
    tr_dock := fun s t e => dock p e (m.b s) (m.b t) h.toLisseCohomology },
    ⟨h.toLisseCohomology, fun _ _ _ => (expresses ..).eq,
      fun _ _ _ _ _ => (reads_stroke ..).eq⟩, ?_⟩
  intro R hR
  apply Eq.symm
  exact ArithmeticSystem.ext (funext fun _ => funext fun _ => funext fun _ => hR.stroke_tr ..)
    (funext fun _ => funext fun _ => funext fun _ => change_shift hR ..)

lemma conj [ArtinKit] (h : m.DefinesArithmeticTransport R)
    {K : Type} [Field K] [IsAlgClosed K] {f : H.A →+* K} {Y : Cell (SchFT K)}
    {u : Cell.Along Y X (Sp.map f)} (hu : u.IsCart)
    (s t : H.Mark) (w : ℂ →+* ℂ) (c : ∀ a, w (H.loc s a) = H.loc t a)
    {x y : K →+* ℂ} (hx : (Sp.map f).pt (Sp.pt x) = H.seat (H.loc s))
    (hy : (Sp.map f).pt (Sp.pt y) = H.seat (H.loc t)) (xy : ∀ a, w (x a) = y a) :
    Expresses (R.tr s t (H.via w c)).val
      (u.etLift p i hx ∘ m.b s) (u.etLift p i hy ∘ m.b t) := by
  have e : w.comp x = y := RingHom.ext xy
  subst y
  let z : (Sp H.A).GeomPt := ⟨⟨K⟩, Sp.map f⟩
  let b : EtEmbedding z (H.port (H.loc s)) := ⟨x, congrArg Scheme.pt.hom hx⟩
  let d := (H.carrier w c).comp b
  let l : X.Leg z := ⟨Y,u,hu⟩
  let a := baseLeg X (H.seat (H.loc s))
  let r := baseLeg X (H.seat (H.loc t))
  have h' : Reads h.ready p i (m.b s) (m.b t) (H.via w c) (R.tr s t (H.via w c)) :=
    fun _ _ => ⟨h.tr s t _ _ _⟩
  refine Expresses.of_mapₛₗ (rat_bij h.ready p i l r d.path).injective
    ((h' a r).congr (fun j => ?_) (fun j => (tr_lift h.ready p i d hy l r _).symm))
  rw [EtEmbedding.comp_path, ride_trans h.ready p i l a]
  exact congrArg _ (tr_lift h.ready p i b hx l a _).symm

end MarkingsProof

public theorem BettiMarkingLaws.of_prerequisites [Etale.CohomologyTheory] [Betti.StiffGeometry] [ArtinKit] [Rules] :
    BettiMarkingLaws where
  solid := MarkingsProof.solid
  sound := MarkingsProof.sound
  marking := MarkingsProof.through
  move := MarkingsProof.move
  pull m f u hu := MarkingsProof.pull m f u hu
  lattice H X hX i := by
    obtain ⟨d,b,hb⟩ := X.exists_integralBasis (H.seat (H.loc H.zero)) i
    exact ⟨d,MarkingsProof.lattice_of hX b hb⟩
  lattice_same {H} _ _ i hX m := by
    obtain ⟨b,hb⟩ := exists_integral i (m.b H.zero)
    exact MarkingsProof.lattice_of hX b hb
  integral_basis := MarkingsProof.integral_basis
  rod p _ H _ _ _ _ _ hX m := MarkingsProof.rod m p (MarkingsProof.sound H hX)
  integral := MarkingsProof.integral
  basis p _ _ _ _ i m s l := ⟨_, funext (axes_apply p i _ l), fun h => axes_integral p i (h s) l⟩
  conj := MarkingsProof.conj

public theorem ArithmeticComparisonLaws.of_prerequisites [BettiMarkingLaws] [ArtinKit] : ArithmeticComparisonLaws :=
  ⟨‹_›, ‹_›⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
