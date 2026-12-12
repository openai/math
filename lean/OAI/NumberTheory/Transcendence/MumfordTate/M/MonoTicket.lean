module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFrame
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamBig
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkIsBeacon
public import OAI.NumberTheory.Transcendence.MumfordTate.M.WalkProbe

/-! # Measuring curves on the tame family

Putting together frames, curve geometry and stages. Transport of
the codes is the actual Betti transport used in the premeasurement
goal.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily

open Betti Curves

variable {F : Farm}

structure Ticket (G : TameFamily F) where
  m : ℕ
  C : NcfLine (Cube (Fin F.n)) (Fin m) ℚ
  beacon : C.Beacon F.r
  a : ℚ
  anchor : C.Anchors a
  view : G.Frame C.ordinary

namespace Ticket

variable {G : TameFamily F} (T : G.Ticket)

abbrev stage : Stage where
  n := F.n
  ι := Fin T.m
  C := T.C
  r := F.r
  beacon := T.beacon
  a := T.a
  anchor := T.anchor

abbrev base := T.stage.base

def g : C(T.base.plane,G.good) := T.view.g.comp T.stage.ordProbe

def HasMark (p : Nat.Primes) : Prop :=
  T.stage.Fortified p ∧
  ∃ v : T.stage.hereB ℤ, T.stage.IsBeacon v ∧ Bright v

lemma exists_capturing [Survival] (curves : G.HasCurvesBig)
    (p : Nat.Primes) {x : G.good} {n : ℕ} (γ : Fin n → πpath x x) :
    ∃ T : G.Ticket, T.HasMark p ∧ Captures T.g γ := by
  obtain ⟨B,big,fort,capt⟩ := curves p γ
  obtain ⟨a,ha,h⟩ := ((B.C.eventually_anchors fort.1.integral big.card).and
    (Survival.eventually_isBeacon B.C B.beacon F.projective B.witness)).exists
  obtain ⟨panel⟩ := Cube.exists_panel (X := B.C.ordinary) (fun _ => B.cube.closed _)
  let T : G.Ticket := ⟨B.m,B.C,B.beacon,a,ha,⟨B.slice,B.cube,panel⟩⟩
  exact ⟨T,⟨fort,h ha⟩, capt.of_factor _
    ⟨_,T.stage.planeOrd.symm.continuous⟩
    (fun z => congrArg _ (T.stage.planeOrd.apply_symm_apply z))⟩

abbrev g₀ := T.g T.base.anchor

def move (R : Type) [Ring R] {z w : T.base.plane} (γ : πpath z w) :
    G.packet.E R F.d (T.g z) ≃ₗ[R] G.packet.E R F.d (T.g w) :=
  G.packet.tr R F.d (γ.map T.g)

abbrev Sharp : Prop := SharpVariation (T.move ℚ (z := T.base.anchor) (w := T.base.anchor))

open Path.Homotopic.Quotient in
private lemma passSharp {X B S ι : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace S] [PathConnectedSpace S] (V : VanPacket X B)
    (n : ℤ) (g : C(S,V.good)) (a : S)
    {x : V.good} {γ : ι → πpath x x}
    (hγ : SharpVariation (V.tr ℚ n ∘ γ)) (cap : Captures g γ) :
    SharpVariation (fun q : πpath a a => V.tr ℚ n (q.map g)) := by
  obtain ⟨b,r,h⟩ := cap
  let l : πpath a b := .mk (PathConnectedSpace.somePath ..)
  apply hγ.transport _ (V.tr ℚ n ((l.map g).trans r.symm))
  intro i
  obtain ⟨q,hq⟩ := h i
  refine ⟨l.trans (q.trans l.symm), fun y => ?_⟩
  apply (V.tr ℚ n r).injective
  rw [Function.comp_apply, ← V.tr_trans_apply ℚ n (γ i), ← hq]
  simp

lemma exists_sharp [Survival] (curves : G.HasCurvesBig) (p : Nat.Primes)
    (live : G.sharpPencil.Live)
    (fin : ∀ T : G.Ticket, Module.Finite ℚ (G.packet.E ℚ F.d T.g₀)) :
    ∃ T : G.Ticket, T.HasMark p ∧ T.Sharp := by
  obtain ⟨T,_⟩ := exists_capturing curves p (x := G.path_good.nonempty.to_subtype.some) (n := 0)
    (fun _ => .refl _)
  have := fin T
  obtain ⟨n,γ,hγ⟩ := (G.sharpPencil.sharp live T.g₀).finite
  obtain ⟨U,mark,h⟩ := exists_capturing curves p γ
  exact ⟨U,mark,passSharp G.packet F.d U.g U.base.anchor hγ h⟩

/-! ### Endpoint frames -/

variable {k : Type} [Field k] [Algebra ℚ k]
    {s : k →+* ℂ} {x : k} {z : T.base.plane}
    (h : s x = (z : ℂ))

abbrev there : G.Frame (T.stage.fibers x) :=
  T.view.bc (T.stage.ptOrdCart x (T.stage.on_point h))

lemma g_there : (T.there h).g (Sp.pt s) = T.g z :=
  T.view.g_bc (T.stage.ev_pt _ h)

abbrev here := T.there T.stage.based

variable (R : Type) [CommRing R]

abbrev code : subH R (G.outer (T.g z)) F.r →ₗ[R] T.stage.B s x R :=
  (T.there h).code (T.g_there h) R F.r

lemma code_pull (v) :
    (T.stage.entersOrd h (T.stage.on_point h)).pull R (T.view.code
      (t := T.stage.planeOrd z) (a := T.g z) rfl R F.r v) = T.code h R v :=
  T.view.pullB_code rfl R F.r _ _ v

lemma walk_code [StiffGeometry] (γ : Path T.base.anchor z) (v) :
    T.stage.walk R s x h (.mk γ) (T.code T.stage.based R v) =
      T.code h R (subPull R _ (route_outer (γ.map T.g.continuous)) _ v) := by
  rw [← code_pull, ← code_pull]
  obtain ⟨y,h₀,h₁⟩ := T.view.horizontal R F.r
    (T.stage.ordProbe.comp γ.toContinuousMap)
    (γ.map T.g.continuous) (fun _ => rfl)
    (t := T.stage.planeOrd T.base.anchor) (t' := T.stage.planeOrd z) rfl rfl
    (congrArg T.stage.ordProbe γ.source)
    (congrArg T.stage.ordProbe γ.target)
    v
  rw [← h₀, ← h₁]
  have t := T.stage.trip_ev R _ T.stage.based h T.stage.isCart_ordLine
    (T.stage.entersOrd T.stage.based T.stage.here)
    (T.stage.entersOrd h (T.stage.on_point h)) γ
    (T.stage.ordProbe.comp γ.toContinuousMap) (.id _) (fun _ => rfl)
    (p := 0) (p' := 1) (congrArg T.stage.ordProbe γ.source)
    (congrArg T.stage.ordProbe γ.target) rfl rfl y
  exact t

end Ticket

end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily
