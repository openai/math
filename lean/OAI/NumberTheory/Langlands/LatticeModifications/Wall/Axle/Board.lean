module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Shade

/-!
# Surjectivity through shade
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open AG Space Shape Scene MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}

variable {F : FieldOver R.toGround} {t : unitBall F.K}

open _root_.CategoryTheory

lemma spot_point {X : Space R.k} (x : X R.home) :
    spot x = point x ⊥ := by
  erw [spot,bpt,basePt,ptMap_point,comp_app,ptIso_hom_app,fromBase_baseAlg,
    ofPoint_app,X.map_id]

lemma center_red {X : Space R.k} (x : X F.ring) :
    F.naturalEnv.center x = spot (X.map F.red x) := by
  rw [spot_point,point_map]
  refine congrArg (point x) (PrimeSpectrum.ext ?_)
  symm
  apply IsLocalRing.eq_maximalIdeal
  apply RingHom.ker_isMaximal_of_surjective (F.residue)
  intro x
  exact ⟨algebraMap _ _ x, AlgHom.commutes _ x⟩

lemma red_time (ht : ‖t‖ < 1) (u : R.line F.ring)
    (hu : core.proj R.p _ u = (t : F.ring)) :
    R.line.map F.red u = (0 : R.Coord _) := by
  apply (ConcreteCategory.bijective_of_isIso (core.proj R.p R.home)).1
  rw [map_zero]
  refine (congrArg (fun f => f.hom u) (core.map_proj R.p F.red)).trans ?_
  change F.residue (core.proj R.p _ u) = 0
  rw [hu]
  exact F.residue_eq_zero.mpr ht

lemma forget_surj {m : ℕ} [NeZero m] {A : R.Alg}
    (x : S.atlas m A) : ∃ y, (S.forget le_top).app y = x :=
  ⟨Matrices.map JetRing.of (Increment.roll (Increment.good_decode x)),
    (congrArg (fun f => Matrices.map f (Increment.roll (Increment.good_decode x)))
      (show (JetRing.lower le_top).comp JetRing.of = JetRing.of from
        RingHom.ext (JetRing.lower_of le_top))).trans
      (Increment.turn_decode x)⟩

variable [FlightLaw S]

lemma Abundant.arrived {b : Badge S R.home}
    (Z : Screen D S) [NeZero Z.level] (h : Abundant S Z.level)
    (C : Scene S F) (ht : ‖t‖ < 1)
    (x : Z.space F.ring) (hu : core.proj R.p _ (Z.t.app x) = (t : F.ring))
    (hx : spot (Z.base.app (Z.space.map F.red x)) ∈ b.shade Z.level) :
    ∃ (y : C.Framed), ∃ d, Z.reading.Arrived t y.pilot d x := by
  obtain ⟨v,hv⟩ := forget_surj (Z.base.app x)
  rw [Z.base.naturality,← hv,← Hom.naturality] at hx
  obtain ⟨c,hc,e⟩ := h _ _ hx
  obtain ⟨y,ey⟩ := FlightLaw.realized C ⟨v,b.act c hc,e.symm⟩
  have hy : Z.base.app x = (S.forget le_top).app y.pilot.data := by
    rw [ey,← hv]
  let z : Z.sp R.home := ⟨Z.space.map F.red x, by
    rw [Z.t.naturality]
    exact red_time ht _ hu⟩
  obtain ⟨d,hd⟩ := Z.reading.surj (K := R.k) y.pilot.badge.inspector z (by
    change Z.base.app (Z.space.map F.red x) = (S.forget le_top).app y.pilot.badge.data
    rw [Z.base.naturality,hy,← Hom.naturality,y.pilot.red])
  exact ⟨y,d,hu,hy,by rw [hd]; rfl⟩

open Filter

lemma board [ShadeLaw S] (b : Badge S R.home) :
    ∃ l, ∀ {D : Setting R} (Z : Screen D S), Z.Valid → l ≤ Z.level →
      ∀ {F : FieldOver R.toGround} (C : Scene S F)
        {t : unitBall F.K}, t ≠ 0 → ‖t‖ < 1 →
        ∀ x : Z.space F.ring,
          core.proj R.p _ (Z.t.app x) = (t : F.ring) →
          ptMap Z.base (F.naturalEnv.center x) ∈ b.shade Z.level →
          ∃ (y : C.Framed), ∃ d, Z.reading.Arrived t y.pilot d x := by
  obtain ⟨l,H⟩ := eventually_atTop.mp
    ((ShadeLaw.often (S := S)).and (eventually_gt_atTop 0))
  refine ⟨l, fun {D} Z _ le {_} C {_} _ ht x hu hx => ?_⟩
  have : NeZero Z.level := ⟨(H _ le).2.ne'⟩
  rw [center_red,spot_map] at hx
  exact (H _ le).1.arrived Z C ht x hu hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
