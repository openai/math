module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoMachine
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Pre

/-!
# Calibrating the reader

We construct lattice coordinates giving a full premeasurement.
The map to total cohomology has the required injectivity, covariance
and range.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily.Ticket

open Betti Curves Cell Matrix Module

variable {F : Farm} {G : TameFamily F} (T : G.Ticket)
    [StiffGeometry] [Cube.BettiPair]

local notation "s₀" => algebraMap ℚ ℂ

structure Calibration (p : Nat.Primes) where
  d : G.Dial ℚ
  dc : G.Dial ℂ
  up : d.Up dc
  fortified : T.stage.Fortified p
  c : T.stage.hereB ℤ
  beacon : T.stage.IsBeacon c
  ne : (T.reader d).W (T.castMark c) ≠ 0
  det (e) : (∀ γ, (T.reader d).R (T.walk ℚ γ (T.castMark c)) e = 0) → e = 0
  u : ℕ
  f : ℕ
  t : ℕ
  b : Basis (Fin u ⊕ Fin f ⊕ Fin t) ℚ (T.stage.hereB ℚ)
  based : T.stage.Based b
  A : GL (Fin f) ℚ
  Q : (Fin t → ℚ) →ₗ[ℚ] G.Env ℚ
  split : (T.reader d).Split b A Q

variable {T} {p : Nat.Primes}

lemma calibrate [HBFinite] [AnRegular] [Poincare] (hr : RichRestriction) (v : F.Vanish)
    (mark : T.HasMark p) (sharp : T.Sharp) :
    Nonempty (T.Calibration p) := by
  obtain ⟨d,dc,h⟩ := T.dials hr v
  obtain ⟨fort,c,bri,bright⟩ := mark
  have det := T.separate d sharp hr c bright
  have ex : (T.reader d).Exact := T.start.reader_exact G.hostRat hr d
  have sep : (T.reader d).Separated := fun e he => det e (fun _ => he _)
  obtain ⟨u,f,t,b,based,x,y⟩ := (T.stage.atPt T.a).exists_integralBasis_flag _ _ ex.le
  have ad : (T.reader d).Adapted b := ⟨x,y⟩
  obtain ⟨A,Q,sp⟩ := ad.split ex sep
  exact ⟨⟨d,dc,h,fort,c,bri,T.start.W_ne_zero G.hostRat hr d c bright,
    det,u,f,t,b,based,A,Q,sp⟩⟩

namespace Calibration

variable (C : T.Calibration p)

abbrev probe : Probe T.base (Fin C.u) (Fin C.f) (Fin C.t) where
  mon := T.stage.monodromy C.b C.based
  η := C.based.coords C.c
  b := C.A

abbrev setup : Setup where
  toStage := T.stage
  u := C.u
  f := C.f
  t := C.t
  P := C.probe
  b := C.b

abbrev η := T.castMark C.c

lemma ηQ : C.probe.ηQ = C.b.equivFun C.η :=
  funext (C.based.coords_apply C.c)

lemma monQ (γ) :
    (C.probe.monQ γ).val = LinearMap.toMatrix C.b C.b (T.walk ℚ γ).toLinearMap :=
  T.stage.monodromy_matrix C.b C.based γ

variable [AnRegular] [Poincare]

lemma valid : C.probe.Valid where
  good γ :=
    C.split.good_one ⟨_,_,(T.relay T.stage.based C.d γ).symmetry,(C.monQ γ).symm⟩
  ne := by
    intro hn
    apply C.ne
    rw [← C.split.letter_zero, Reader.letter_def, ← C.ηQ]
    ext i
    exact (congrArg (algebraMap ℤ ℚ) (congrFun hn i)).trans (map_zero _)
  span := by
    have h γ :
        readVec ((C.probe.monQ γ).val *ᵥ C.probe.ηQ) = Reader.read C.b (T.walk ℚ γ C.η) := by
      rw [C.monQ,C.ηQ,Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr]
      rfl
    simp only [h]
    exact C.split.span _ C.det

lemma prepared : C.setup.Prepared where
  valid := C.valid
  integral := C.based
  mon := C.monQ
  mark := ⟨C.c,C.beacon,rfl⟩

variable [HBFinite]

abbrev bC :=
  (T.stage.atPt T.a).castBasis (Sp.pt s₀) F.r ℚ ℂ C.b

lemma splitC :
    ∃ Qc, (T.reader C.dc).Split C.bC C.probe.bC Qc ∧
      ∀ x, Qc (s₀ ∘ x) = G.castEnv ℚ ℂ (C.Q x) :=
  (T.start.reader_bc G.hostRat C.up).split C.split _
    (fun _ => castBasis_apply ..) (fun _ _ => castBasis_repr ..)

variable [KunB]

lemma sym (g : Gauge s₀) :
    (T.reader C.dc).Sym C.bC (g.chi ^ F.r) (C.setup.universal.T g)
      (G.hostRat.envAct g) :=
  ⟨_,_,T.start.reader_symmetry G.hostRat C.dc g,
    (g.matrix_actB C.b).trans (g.val_gl C.b).symm⟩

lemma sym_there {k : Type} [Field k] [Algebra ℚ k] {s : k →+* ℂ}
    (B : G.Host s) (g : Gauge s) {x : k} {z : T.base.plane} (h : s x = (z:ℂ))
    (γ : πpath T.base.anchor z) :
    (T.reader C.dc).Sym C.bC (g.chi ^ F.r) ((C.setup.there s x h γ).T g)
      (B.envAct g) := by
  let b := C.setup.atBasis s x h γ
  refine (T.relay h C.dc γ).cross ?_ ⟨_,_,(T.stop h).reader_symmetry B C.dc g,
    (g.matrix_actB b).trans (g.val_gl b).symm⟩
  intro i
  rw [castBasis_apply,bC,castBasis_apply]
  unfold b
  rw [Setup.atBasis_apply]
  exact T.stage.coeff_walk ..

lemma full : C.setup.Full p where
  toPrepared := C.prepared
  fortified := C.fortified
  stable g := by
    obtain ⟨_,s,-⟩ := C.splitC
    exact s.good (C.sym g)
  uniform := by
    obtain ⟨_,s,-⟩ := C.splitC
    intro z x h γ g
    have y := C.sym_there (G.hostBC _) g h γ
    have e : tblock ((C.setup.there _ _ h γ).T g).val = tblock (C.setup.again.T g).val :=
      s.unique y (C.sym_there _ g C.setup.basedQbar (.refl _))
    rw [← e]
    exact s.good y

end Calibration

end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily.Ticket

/-! ### Output -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily

open Betti Cell Matrix Function

variable {F : Farm} (G : TameFamily F) [HBFinite]

local notation "s₀" => algebraMap ℚ ℂ

structure Readout (S : Setup) where
  Q : (S.T → ℚ) →ₗ[ℚ] G.Env ℚ
  Qc : (S.T → ℂ) →ₗ[ℂ] G.Env ℂ
  inj : Injective Q
  onto : Surjective (G.ontoAffine ℚ F.d ∘ₗ Q)
  bc (x) : Qc (s₀ ∘ x) = G.castEnv ℚ ℂ (Q x)
  act (g : Gauge s₀) (x) :
    g.ordinary G.S F.d (Qc x) = g.chi ^ F.r • Qc ((S.univ.T g).val *ᵥ x)

lemma readout [AnRegular] [Poincare] [KunB] [Cube.BettiPair] [Survival] [StiffGeometry]
    (hr : RichRestriction) (wl : WeakLefschetz.Affine)
    (curves : G.HasCurvesBig) (v : F.Vanish) (live : G.sharpPencil.Live)
    (p : Nat.Primes) :
    ∃ S : Setup, S.Full p ∧ Nonempty (G.Readout S) := by
  obtain ⟨T,m,h⟩ := Ticket.exists_sharp curves p live (fun T => T.finite)
  obtain ⟨C⟩ := Ticket.calibrate hr v m h
  obtain ⟨Qc,s,bc⟩ := C.splitC
  refine ⟨C.setup,C.full,⟨C.Q,Qc,C.split.inj,?_,bc,?_⟩⟩
  · intro x
    obtain ⟨e,rfl⟩ := T.start.surject wl x
    exact ⟨_,congrArg (G.ontoAffine ℚ F.d) (C.split.factor e).symm⟩
  · intro g x
    rw [← Host.envAct_rat,C.full.stable.shadow_eq g]
    exact s.transform (C.sym g) _ x

end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily
