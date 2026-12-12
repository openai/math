module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.NcfSearch
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsTest
public import OAI.NumberTheory.Transcendence.Eff.Primes

/-! # Computations on measuring lines

Fibers are especially convenient with framed presentations.
They use the very same names as the total space (over fixed base point).
We also handle the beacon and fortification tests, completing `NcfAPI`.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.NcfProof

open AGFrame Symbolic

open MumfordTate.M Polynomial


/-! ## Restriction to a fiber -/

lemma restrictScheme :
    Can (ERING R S, ESCH R Y B, INPUT f : Y ⟶ B,
      ALL (u : (base (Sp S)).X ⟶ B.X) (Z : SchFT S) (g : Z.X ⟶ Y.X)
        (h : IsPullback g Z.π f.hom u), fullMapData (base (Sp S)) B u ⟶ₑ
          letI := restrict f u g h
          schemeData Z) := by
  eff_intro' R S Y B f u Z g h
  let := restrict f u g h
  eff_change schemeData Z
  eff_apply introScheme
  · eff
  · eff_change getE (arity Y); eff
  eff_intro' A ρ G a b +ha +hb
  change Vars Y → A at a b
  eff_change kTuple (ι := Vars Y) G a at ha
  eff_change kTuple (ι := Vars Y) G b at hb
  let p : B.pt (B.π.pt (u.pt (Sp.pt ρ))) := ⟨_, rfl⟩
  eff_have : kNames G B p.val
  · eff_change kNames G B (u.pt (Sp.pt ρ)); eff
  eff_kvia ∃ y : Y.pt (B.π.pt (u.pt (Sp.pt ρ))),
    f.pt y = p ∧ names a y.val ∧ names b y.val
  · eff
  · constructor
    · rintro ⟨⟨y, _⟩, e, t⟩
      have k : f.hom.pt y = u.pt (Sp.pt ρ) := congrArg Subtype.val e
      refine ⟨⟨h.ptLift _ _ k, h.ptLift_snd ..⟩, ?_⟩
      change names a (g.pt (h.ptLift _ _ k)) ∧ names b (g.pt (h.ptLift _ _ k))
      rwa [h.ptLift_fst]
    · rintro ⟨⟨z, ez⟩, t⟩
      have e := h.pt_comm z
      rw [ez] at e
      exact ⟨⟨g.pt z, by rw [← f.pt_over, e]⟩, Subtype.ext e, t⟩

lemma restrictData :
    Can (ERING R S, ESCH R Y B, INPUT f : Y ⟶ B,
      ALL (u : (base (Sp S)).X ⟶ B.X) (Z : SchFT S) (g : Z.X ⟶ Y.X)
        (h : IsPullback g Z.π f.hom u), fullMapData (base (Sp S)) B u ⟶ₑ
          letI := restrict f u g h
          schemeData Z ∧ₑ fullMapData Z Y g) := by
  eff_intro' R S Y B f u Z g h
  let := restrict f u g h
  eff_have : schemeData Z
  · eff_apply restrictScheme R S Y B f u Z g h <;> eff
  eff_split
  · eff
  eff_aux eff_apply introFull
  eff_intro' A ρ G x hx
  eff_split
  · eff_change kNames G Z x
    eff
  · rw [← f.pt_over, h.pt_comm, hx]
    eff

/-! ## Change of base of a measuring diagram -/

@[local effect] lemma bcObj :
    Can (ERING R A, ECAT J, LAB ι, ENCF J ι R C, ALL u : Sp A ⟶ C.S,
      fullMapData (base (Sp A)) C.curve u ⟶ₑ
        INPUT j, schemeData ((baseChangeDiag C.F u).obj j) ∧ₑ
        fullMapData ((baseChangeDiag C.F u).obj j) (C.total.obj j)
          ((cartNat C.F u).app j).hom) := by
  eff_intro' R A J ι C u j
  eff_apply restrictData R A (C.total.obj j) C.curve (C.toCurve j) u
    ((baseChangeDiag C.F u).obj j) _ ((cartNat C.F u).app j).pb <;> eff

@[local effect] lemma bc : GoalOf @NcfAPI.bc := by
  eff_intro' R A J ι C u
  eff_split
  · eff_split
    · eff
    eff_intro i j f
    eff_aux eff_apply introHom
    eff_intro' T ρ G x _
    eff_change kNames G (C.total.obj j)
      (((cartNat C.F u).app j).hom.pt (((baseChangeDiag C.F u).map f).hom.pt x))
    rw [← Scheme.pt.pt_comp, CartNat.naturality, Scheme.pt.pt_comp]
    eff_change kNames G (C.total.obj j)
      ((C.total.map f).hom.pt (((cartNat C.F u).app i).hom.pt x))
    eff
  · eff

lemma factor : GoalOf @NcfAPI.factor := by
  eff_intro' R A B J ι C u v w h j
  eff_aux eff_apply introCart
  eff_intro' T ρ G x
  eff_change kNames G (C.total.obj j)
    (((cartNat C.F v).app j).hom.pt
      ((((cartNat C.F u).factor (cartNat C.F v) w h).app j).hom.pt x.val))
  rw [← Scheme.pt.pt_comp, CartNat.factor_hom]
  eff_change kNames G ((baseChangeDiag C.F u).obj j) x.val
  eff

/-! ## Chart operations -/

variable [AG]

@[local effect] lemma inc : GoalOf @NcfAPI.inc := by
  eff_intro' R L c
  eff_split
  · rw [← Category.id_comp c.inc]
    eff_apply FullMapAPI.comp (Y := A1 R)
    all_goals try eff
    eff_change fullMapData (A1 R) L.curve (L.chartHom c).hom
    eff
  · eff_change fullMapData (A1 R) L.curve (L.chartHom c).hom
    eff

@[local effect] lemma place : GoalOf @NcfAPI.place := by
  eff_intro' R A L c f x
  rw [MeasuringChart.place]
  eff_apply FullMapAPI.comp (Y := base (Sp R[X])) <;> eff

lemma ord : GoalOf @NcfAPI.ord := by
  simp only [LineGeometry.ord_eq_place]
  eff

lemma chartV : GoalOf @NcfAPI.chartV := by
  eff_intro' R J ι C c j i
  eff_apply SubAPI.idealPreimage (Y := C.total.obj j)
    (f := ((cartNat C.F c.inc).app j).hom) <;> eff

/-! ## Beacons and integral models -/

@[local effect] lemma zero : GoalOf @NcfAPI.zero := by
  eff_intro' R Y
  let I : (base (Sp R[X])).X.IdealSheafData := Sp.ideal (Ideal.span {Polynomial.X})
  have : zeroFiber Y = Y.toBase.hom ⁻¹' (I.support : Set _) := by
    ext y
    exact ((Sp.mem_support_ideal (Ideal.span {Polynomial.X}) (Y.π y)).trans (Ideal.span_singleton_le_iff_mem _)).symm
  rw [this]; eff

lemma face : GoalOf @NcfAPI.face := by
  eff_intro' R α F r b i
  have : ((b.openFace i : Set _)ᶜ) = b.face i := compl_compl _
  rw [← this]; eff

omit [AG] in
lemma range_openFace {R α : Type} [CommRing R] (F : Cube α ⥤ SchFT R[X])
    (r : ℕ) (U : Fin (r+2) → (F.obj Cube.empty).X.Opens) :
    (∃ b : Beacon F r, b.openFace = U) ↔
      zeroFiber (F.obj Cube.empty) ⊆ (⋃ i, (U i : Set _)ᶜ) ∧
      zeroFiber (F.obj Cube.empty) ⊆ (⋃ i, (U i : Set _)) ∧
      ∀ i, Set.MapsTo (F.map (Cube.stop (.one i))).hom
        (zeroFiber (F.obj (.one i))) (U 0 : Set _)ᶜ := by
  constructor
  · rintro ⟨b, rfl⟩
    simp only [Beacon.openFace, TopologicalSpace.Opens.coe_mk, compl_compl]
    exact ⟨fun x hx => Set.mem_iUnion.mpr (b.cover x hx),
      fun x hx => Set.mem_iUnion.mpr (b.separated x hx), b.boundary⟩
  · rintro ⟨c, s, p⟩
    refine ⟨⟨fun i => (U i : Set _)ᶜ, fun i => (U i).isOpen.isClosed_compl,
      fun x hx => Set.mem_iUnion.mp (c hx),
      fun x hx => (Set.mem_iUnion.mp (s hx)).imp fun i h n => n h, p⟩, ?_⟩
    exact funext fun _ => SetLike.coe_injective (compl_compl _)

@[local effect] lemma beacons : GoalOf @NcfAPI.beacons := by
  eff_intro' R α F r
  eff_split
  · eff_enum_rel fun (u : {U // ∃ b : Beacon F r, b.openFace = U}) b => b.openFace = u.val
    · exact fun u => u.property
    · exact fun b => ⟨⟨_, b, rfl⟩, rfl⟩
    · eff_apply can_enum_subtype
      · eff
      · simp only [range_openFace]; eff
    · eff_intro u b h
      eff_change getE b.openFace
      rw [h]; eff
  · eff_intro b c
    eff_semi_via b.openFace = c.openFace
    · eff
    · refine ⟨fun e => Beacon.ext (funext fun i => ?_), congrArg _⟩
      exact compl_injective (SetLike.coe_injective.eq_iff.mpr (congrFun e i))

@[effect] lemma beaconBC :
    Can (ERING R S, EFIN α, EDIAG (Cube α) R[X] F, EDIAG (Cube α) S[X] G,
      INPUT (g : R[X] →+* S[X]) (a : CartNat (Sp.map g) G F),
      INPUT (r : ℕ) (b : Beacon F r), ALL h, getE (b.baseChange a h)) := by
  eff_intro' R S α F G g a r b h i
  eff_change getE ((a.app Cube.empty).hom ⁻¹ᵁ b.openFace i)
  eff

open Beacon

omit [AG] in
@[effect] lemma scaleData :
    Can (INPUT p : Nat.Primes, getE (scale p)) := by
  unfold scale; eff

@[effect] lemma hasModel :
    Can (EFIN α, EDIAG (Cube α) ℚ[X] F,
      INPUT (p : Nat.Primes) (r : ℕ) (b : Beacon F r), semi (Nonempty (b.Model p))) := by
  eff_intro' α F p r b
  eff_semi_via ∃ (G : DDiagram (Cube α) ℤ[X]) (a : CartNat (Sp.map (scale p)) F G.obj)
      (c : Beacon G.obj r),
    (∀ j, IsProjective (G.obj.obj j).π) ∧ c.baseChange a (dvd_scale_X p) = b
  · eff
  · refine ⟨fun ⟨G, a, c, h, e⟩ => ⟨⟨G.obj, h, a, c, e⟩⟩, ?_⟩
    rintro ⟨⟨G, h, a, c, e⟩⟩
    let : ∀ j, AGFrame (G.obj j) := fun _ => Classical.ofNonempty
    exact ⟨displayDiagram G, a, c, h, e⟩

lemma fortified : GoalOf @NcfAPI.fortified := by
  unfold NcfLine.Fortified Shape LineGeometry.d
  eff

theorem assemblyStep : NcfAPI where
  lines := lines
  charts := charts
  inc := inc
  place := place
  ord := ord
  bc := bc
  factor := factor
  chartV := chartV
  zero := zero
  beacons := beacons
  face := face
  fortified := fortified

end OAI.NumberTheory.Transcendence.Effective.NcfProof
