module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Transport
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Tags
import OAI.NumberTheory.Transcendence.PeriodRelations.GaloisSpecialization
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.Duality
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleCard
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PacketCount
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.EmbeddingPackets

/-!
# Specifying the transport — proof
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open MarkedSystems ReturnBounds AlgebraicGeometry

variable {Z : Hall} {M : Dart Z}

theorem exists_etaleActionCover (M : Dart Z) : Nonempty (EtaleActionCover M) := by
  obtain ⟨T,_,_,_,_,e,he⟩ := EtalePathAction.realize M.act M.local_act
  exact ⟨{
    T := T
    fiber := fun s => e.trans (Z.thread s)
    transport := fun s t p i =>
      (Hall.thread_transport s t p (e i)).trans (congrArg (Z.thread t) (he _ _))
  }⟩

namespace EtaleActionCover

variable (C : EtaleActionCover M)

lemma zero (p : Z.Anchor) (i) :
    EtalePathAction.sol p (C.fiber Z.zero i) = C.fiber Z.zero (M.act p i) := by
  refine (C.transport Z.zero Z.zero p i).trans ?_
  rw [Z.moor_anchor]

lemma thread (s : Z.Mark) (i) :
    Z.thread s (C.fiber Z.zero i) = C.fiber s i := by
  let q := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath Z.zero s)
  refine (C.transport Z.zero s (Z.sail (q.map Z.loc)) i).trans ?_
  rw [Z.moor_sail, map_one]
  rfl

lemma connected : ConnectedSpace (Sp C.T) := by
  let x := (Z.loc Z.zero).toRingHom
  let i : M.I := Classical.ofNonempty
  refine OAI.NumberTheory.Transcendence.PeriodRelations.GaloisSpecialization.connected_cover ((EtalePathAction.read x).symm (C.fiber Z.zero i)) ?_
  intro a
  obtain ⟨j,hj⟩ := (C.fiber Z.zero).surjective (EtalePathAction.read x a)
  obtain ⟨p,rfl⟩ := M.transitive i j
  exact ⟨p, (EtalePathAction.read x).injective ((C.zero p i).trans hj)⟩

-- As GateAmplification.More.ExplicitProof
lemma domain : IsDomain C.T := by
  let _ := C.connected
  let f := (algebraMap Z.A C.T).comp (algebraMap Z.E Z.A)
  have : Smooth (Sp.map f) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.Smooth.comp
      (RingHom.smooth_algebraMap.mpr inferInstance)
      (RingHom.smooth_algebraMap.mpr inferInstance))
  exact (affine_isIntegral_iff _).mp (Sp.map f).isIntegral_of_smooth

lemma degree : Module.finrank Z.A C.T = Nat.card M.I := by
  let _ := (Z.loc Z.zero).toRingHom.toAlgebra
  rw [← etale_card Z.A C.T ℂ]
  exact (Nat.card_congr ((C.fiber Z.zero).trans Sol.equivAlgHom)).symm

theorem slopes : Slopes C := by
  refine ⟨C.domain, C.degree, fun C' => ?_⟩
  obtain ⟨f,hf⟩ := EtalePathAction.full_iso ((C'.fiber Z.zero).symm.trans (C.fiber Z.zero)) (fun p a => by
    obtain ⟨i,rfl⟩ := (C'.fiber _).surjective a
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, C.zero p i, C'.zero p i, Equiv.trans_apply,
      Equiv.symm_apply_apply])
  have at_zero (i) : (C'.fiber Z.zero i).comp f.toAlgHom = C.fiber Z.zero i := by
    rw [hf, Equiv.trans_apply, Equiv.symm_apply_apply]
  refine ⟨f, fun s i => ?_, fun g hg => ?_⟩
  · rw [← C.thread s i, ← C'.thread s i, ← at_zero]
    exact (EtalePathAction.sol_comp (Z.rope s) _ _).symm
  · have e : g.toAlgHom = f.toAlgHom := EtalePathAction.faithful (x := (Z.loc Z.zero).toRingHom) _ _ fun a => by
      obtain ⟨i,rfl⟩ := (C'.fiber _).surjective a
      rw [hg, at_zero]
    have := DFunLike.congr_fun e
    exact AlgEquiv.ext this

variable {σ : Type} [Fintype σ]

theorem lifts (P : Port Z σ) : Lifts C P := by
  have ct (i a) : Continuous (fun s => C.fiber s i a) := by
    simpa only [C.thread] using Hall.thread_cont (C.fiber Z.zero i) a
  let z : P.disk := ⟨P.center, Metric.mem_ball_self P.pos⟩
  have : PathConnectedSpace P.disk := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_ball ..).isPathConnected ⟨_,z.prop⟩)
  let g : C(P.disk, Z.Pt) := Z.loc.comp ⟨_, P.continuous.domRestrict⟩
  refine ⟨fun i a => (ct i a).comp_continuousOn P.continuous, ?_⟩
  intro v hv hr
  let s (x : P.disk) : Sol (g x).toRingHom C.T := ⟨v x, hr _ x.prop⟩
  obtain ⟨i,e⟩ := (C.fiber (P.mark z)).surjective (s z)
  let t (x : P.disk) : Sol (g x).toRingHom C.T := C.fiber _ i
  refine ⟨i, fun x hx => congrArg Sol.toRingHom (show s ⟨x,hx⟩ = t ⟨x,hx⟩ from ?_), fun j hj => ?_⟩
  · let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z ⟨x,hx⟩)
    rw [← Hall.sol_sail g p s (fun a => (hv a).domRestrict),
      ← Hall.sol_sail g p t (fun a => (ct i a).comp P.continuous.domRestrict)]
    exact congrArg _ e.symm
  apply (C.fiber (P.mark z)).injective
  rw [e]
  have := DFunLike.congr_fun (hj z z.prop).symm
  exact Sol.ext this

theorem sent (P : Port Z σ) : Sent C P :=
  fun _ h i => h _ ((C.lifts P).continuous i) fun z _ => (C.fiber (P.mark z) i).commutes

theorem specified : Specified C := by
  intro c φ φ' s t i j ei ej τ h
  have e : τ.comp (C.fiber s i).toRingHom = (C.fiber t j).toRingHom := by
    rw [← ei, ← ej, ← RingHom.comp_assoc, h]
  have ht (a) : τ (Z.loc s a) = Z.loc t a := by
    have ha : τ (C.fiber s i (algebraMap _ _ a)) = C.fiber t j (algebraMap _ _ a) :=
      DFunLike.congr_fun e (algebraMap _ _ a)
    rw [Sol.commutes, Sol.commutes] at ha
    exact ha
  refine ⟨ht, (C.fiber t).injective ?_⟩
  rw [← C.transport]
  have := DFunLike.congr_fun ((Hall.sol_via τ ht (C.fiber s i)).trans e)
  exact Sol.ext this

end EtaleActionCover

theorem join_embeddings : CanJoin := by
  intro E _ φ φ'
  obtain ⟨τ,rfl⟩ := HodgeBounds.Leaf.realization E φ
  obtain ⟨τ',rfl⟩ := HodgeBounds.Leaf.realization E φ'
  refine ⟨τ.symm.trans τ', RingHom.ext fun x => ?_⟩
  exact congrArg τ' (τ.symm_apply_apply (x : ℂ))

open Module in
private theorem mass_aux (E F : Type) [Field E] [Field F] [Algebra E F]
    [NumberField E] [NumberField F] (P : Set (E →+* ℂ)) :
    (({τ : F →+* ℂ | τ.comp (algebraMap E F) ∈ P}).ncard : ℝ) / finrank ℚ F =
      (P.ncard : ℝ) / finrank ℚ E := by
  rw [ReturnBounds.ncard_comp, ← finrank_mul_finrank ℚ E F, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (finrank_pos (R := E) (M := F)).ne')]

theorem mass : LiftMass := by
  intro E F _ _ h P
  let _ : NumberField E := by constructor
  let _ : NumberField F := by constructor
  let _ := (IntermediateField.inclusion h).toAlgebra
  exact mass_aux E F P

lemma higher {I : Type} [Finite I]
    (P : I → IntermediateField ℚ ℂ → Prop)
    (h : ∀ i, OverSomeNumberField (P i)) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    OverSomeNumberField fun F => E ≤ F ∧ ∀ i, P i F := by
  choose K fd hk using h
  refine ⟨E ⊔ ⨆ i, K i, inferInstance, fun F le => ?_⟩
  exact ⟨le_sup_left.trans le, fun i => hk i F ((le_iSup K i).trans (le_sup_right.trans le))⟩

lemma split_field (s : Z.Mark) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (h : ∀ a, Z.loc s a ∈ E)
    (T : Type) [CommRing T] [Algebra Z.A T] [Module.Finite Z.A T] :
    OverSomeNumberField fun F => ∀ b : Sol (Z.loc s).toRingHom T, ∀ a, b a ∈ F := by
  let x := (Z.loc s).toRingHom
  have := OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.finite_sol (S := T) x
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := Z.A) (M := T)
  have each (b : Sol x T) (a) : OverSomeNumberField fun F => b a ∈ F := by
    have ha := OAI.NumberTheory.Transcendence.PeriodRelations.GaloisSpecialization.algebraic_sol (x.codRestrict E h) (ψ := x) rfl b a
    exact ⟨IntermediateField.adjoin ℚ {b a}, IntermediateField.adjoin.finiteDimensional
      (ha.restrictScalars ℚ).isIntegral, fun F le => le
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))⟩
  obtain ⟨K,fd,hK⟩ := higher (fun z : Sol x T × Fin n => fun F => z.1 (g z.2) ∈ F)
    (fun _ => each _ _) E
  refine ⟨K,fd, fun F le b a => ?_⟩
  have ha : a ∈ Submodule.span Z.A (Set.range g) := hg.symm ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact (hK F le).2 (b,i)
  | zero => rw [map_zero]; exact zero_mem F
  | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul r _ _ hu =>
    rw [Algebra.smul_def, map_mul, Sol.commutes]
    exact mul_mem ((hK F le).1 (h r)) hu

theorem pinning (s : Z.Mark) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (h : ∀ a, Z.loc s a ∈ E) :
    Pinning s := by
  refine ⟨by intros; apply split_field s E h, ?_⟩
  intro G _ _ act hc
  obtain ⟨x⟩ := Tagged.nonempty hc
  obtain ⟨K,fd,hK⟩ := split_field s E h x.T
  refine ⟨K,fd, fun F le τ τ' hτ t ht ht' => ?_⟩
  have e : (Z.via τ ht).sol (Z.thread s (x.e 1)) = (Z.via τ' ht').sol (Z.thread s (x.e 1)) := by
    set b := Z.thread s (x.e 1)
    have g : ((Z.via τ ht).sol b).toRingHom = ((Z.via τ' ht').sol b).toRingHom := by
      rw [Hall.sol_via, Hall.sol_via]
      exact RingHom.ext fun a => hτ ⟨_, hK F le b a⟩
    have := DFunLike.congr_fun g
    exact Sol.ext this
  rw [Hall.thread_transport, Hall.thread_transport, x.move, x.move, mul_one, mul_one] at e
  exact x.e.injective ((Z.thread t).injective e)

public theorem Dispatch.of_prerequisites : Dispatch where
  exists_etaleActionCover := ArithmeticOrbits.exists_etaleActionCover
  slopes := EtaleActionCover.slopes
  lifts := EtaleActionCover.lifts
  specified := EtaleActionCover.specified
  sent := EtaleActionCover.sent
  join := join_embeddings
  mass := ArithmeticOrbits.mass
  pinning := ArithmeticOrbits.pinning
  higher := ArithmeticOrbits.higher

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
