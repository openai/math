module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ArithmeticReturns
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.FiniteOrbits

/-!
# Specifying the transport

*Arithmetic estimates* §4 (1656 ff.). Statement. The arithmetic
fundamental group acts on fibers functorially; we specify not only
the orbit cover and its lifts along the sheet, but how transport along
routes acts with respect to our marking. In particular the rule for
any embeddings in the respective packets (using any automorphism even
between embeddings of the point). And: extensions preserve masses;
any finite list of further markings/transports can be pinned by a high
enough finite extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open ReturnBounds MarkedSystems

variable {Z : Hall}

/-- A finite étale cover realizing the finite orbit. The equivariance
rule on every route uses arithmetic loops in `Anchor` (anchored based on
the marking): follow the marking from mark zero to source, then the
given route, then return from target mark to zero. -/
structure EtaleActionCover (M : Dart Z) where
  T : Type
  [ring : CommRing T]
  [alg : Algebra Z.A T]
  [etale : Algebra.Etale Z.A T]
  [finite : Module.Finite Z.A T]
  fiber (s : Z.Mark) : M.I ≃ Sol (Z.loc s).toRingHom T
  transport (s t : Z.Mark) (p : Z.Route (Z.loc s) (Z.loc t)) (i : M.I) :
    p.sol (fiber s i) = fiber t (M.act (Z.moor s t p) i)

attribute [instance] EtaleActionCover.ring EtaleActionCover.alg EtaleActionCover.etale EtaleActionCover.finite

variable {M : Dart Z}

structure Slopes (C : EtaleActionCover M) : Prop where
  domain : IsDomain C.T
  degree : Module.finrank Z.A C.T = Nat.card M.I
  unique (C' : EtaleActionCover M) :
    ∃! f : C.T ≃ₐ[Z.A] C'.T,
      ∀ s i, (C'.fiber s i).comp f.toAlgHom = C.fiber s i

variable {σ : Type} [Fintype σ]

/-- The lift indexed by i (continuous section). -/
def EtaleActionCover.sectionAt (C : EtaleActionCover M) (P : Port Z σ) (i : M.I) (z : σ → ℂ) : C.T →+* ℂ :=
  (C.fiber (P.mark z) i).toRingHom

structure Lifts (C : EtaleActionCover M) (P : Port Z σ) : Prop where
  continuous (i a) : ContinuousOn (fun z => C.sectionAt P i z a) P.disk
  complete (v : (σ → ℂ) → C.T →+* ℂ)
      (hc : ∀ a, ContinuousOn (fun z => v z a) P.disk)
      (hr : ∀ z ∈ P.disk, ∀ a, v z (algebraMap Z.A C.T a) = Z.loc (P.mark z) a) :
    ∃! i, ∀ z ∈ P.disk, v z = C.sectionAt P i z

/-- Transport by any field embedding acting on the lifted points. In
particular take two embeddings into the respective packets, points `z`
and `z'` witnessing membership, `s` and `t` the marks at `z` and `z'`. -/
def Specified (C : EtaleActionCover M) : Prop :=
  ∀ (c : Catch Z C.T) (φ φ' : c.D →+* ℂ) (s t : Z.Mark) (i j : M.I),
    φ.comp c.point = (C.fiber s i).toRingHom →
    φ'.comp c.point = (C.fiber t j).toRingHom →
    ∀ (τ : ℂ →+* ℂ), τ.comp φ = φ' →
    ∃ h : ∀ a, τ (Z.loc s a) = Z.loc t a,
      M.act (Z.moor s t (Z.via τ h)) i = j

def embMass (E : IntermediateField ℚ ℂ) (P : Set (E →+* ℂ)) : ℝ :=
  (P.ncard : ℝ) / Module.finrank ℚ E

def Sent (C : EtaleActionCover M) (P : Port Z σ) : Prop :=
  ∀ (c : Catch Z C.T), c.Returns P.disk (Z.loc ∘ P.mark) →
    ∀ i, c.δ ≤ embMass c.D (c.packet P.disk (C.sectionAt P i))

def LiftMass : Prop :=
  ∀ {E F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] [FiniteDimensional ℚ F]
    (h : E ≤ F) (P : Set (E →+* ℂ)),
    embMass F {τ | τ.comp (IntermediateField.inclusion h).toRingHom ∈ P} =
      embMass E P

def CanJoin : Prop :=
  ∀ {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    (φ φ' : E →+* ℂ), ∃ τ : ℂ ≃+* ℂ, τ.toRingHom.comp φ = φ'

def OverSomeNumberField (P : IntermediateField ℚ ℂ → Prop) : Prop :=
  ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
    ∀ F : IntermediateField ℚ ℂ, E ≤ F → P F

def Pins (s : Z.Mark) (G : Type) [Group G] (act : Z.Anchor →* G)
    (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ (τ τ' : ℂ →+* ℂ), (∀ x : F, τ x = τ' x) →
    ∀ (t : Z.Mark)
      (h : ∀ a, τ (Z.loc s a) = Z.loc t a)
      (h' : ∀ a, τ' (Z.loc s a) = Z.loc t a),
    act (Z.moor s t (Z.via τ h)) = act (Z.moor s t (Z.via τ' h'))

/-- After some finite extension a given finite fiber is defined there
and a given finite level of transport from s is pinned. -/
structure Pinning (s : Z.Mark) : Prop where
  fibers (T : Type) [CommRing T] [Algebra Z.A T] [Module.Finite Z.A T] [Algebra.Etale Z.A T] :
    OverSomeNumberField fun F => ∀ b : Sol (Z.loc s).toRingHom T, ∀ a, b a ∈ F
  pins (G : Type) [Group G] [Finite G]
      (act : Z.Anchor →* G) (hc : IsLocallyConstant act) :
    OverSomeNumberField (Pins s G act)

/-- Specifying the transport, end of §4 of *Arithmetic estimates*. -/
structure Dispatch : Prop where
  exists_etaleActionCover {Z : Hall} (M : Dart Z) : Nonempty (EtaleActionCover M)
  slopes {Z : Hall} {M : Dart Z} (C : EtaleActionCover M) : Slopes C
  lifts {Z : Hall} {M : Dart Z} (C : EtaleActionCover M)
    {σ : Type} [Fintype σ] (P : Port Z σ) : Lifts C P
  specified {Z : Hall} {M : Dart Z} (C : EtaleActionCover M) : Specified C
  sent {Z : Hall} {M : Dart Z} (C : EtaleActionCover M)
    {σ : Type} [Fintype σ] (P : Port Z σ) : Sent C P
  join : CanJoin
  mass : LiftMass
  pinning {Z : Hall} (s : Z.Mark)
      (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
      (h : ∀ a, Z.loc s a ∈ E) :
    Pinning s
  higher {I : Type} [Finite I]
      (P : I → IntermediateField ℚ ℂ → Prop)
      (h : ∀ i, OverSomeNumberField (P i)) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    OverSomeNumberField fun F => E ≤ F ∧ ∀ i, P i F

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
