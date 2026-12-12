module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix

variable {p : ℕ} [Fact p.Prime] {H J : Hall}
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

local notation "PathQ" => Path.Homotopic.Quotient

namespace ArithmeticSystem

-- Same as the short private lemma `inj` in ArithmeticSystem.
private lemma faithful : Function.Injective
    (GeneralLinearGroup.map (n := n) (algebraMap ℚ ℚ_[p])) :=
  Units.map_injective (Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective)

public section

variable (V : ArithmeticSystem p H n) (x y z : H.Mark)

/-- Betti transport in marked coordinates. -/
@[expose] def betti (γ : PathQ (H.loc x) (H.loc y)) : GL n ℚ :=
  let e := H.covering.monodromy γ ⟨x, rfl⟩
  V.shift e.val y e.property

lemma map_betti (γ : PathQ (H.loc x) (H.loc y)) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (V.betti x y γ) =
      V.tr x y (H.sail γ) := by
  let e := H.covering.monodromy γ ⟨x, rfl⟩
  let Γ : PathQ x e.val := H.covering.liftPathQuotient γ ⟨x, rfl⟩
  have glue {a b c} (δ : PathQ a c) (h : b = c) :
      H.sail δ = (H.sail (δ.cast rfl h)).trans (H.dock h) := by
    subst b; simp
  have ez : H.loc e.val = H.loc y := e.property
  have m : Γ.map H.loc = γ.cast rfl ez := H.covering.map_liftPathQuotient γ ⟨x, rfl⟩
  rw [glue γ ez, ← m, V.tr_trans _ e.val, V.tr_sail, V.tr_dock, mul_one]
  rfl

lemma BettiIntegral.betti {V : ArithmeticSystem p H n} (h : V.BettiIntegral)
    (x y : H.Mark) (γ : PathQ (H.loc x) (H.loc y)) :
    ∃ g : GL n ℤ, GeneralLinearGroup.map (algebraMap ℤ ℚ) g = V.betti x y γ :=
  h _ _ (H.covering.monodromy γ ⟨x, rfl⟩).property

@[simp] lemma betti_loc (γ : PathQ x y) : V.betti x y (γ.map H.loc) = 1 := by
  apply faithful (p := p)
  rw [map_betti, map_one, V.tr_sail]

@[simp] lemma betti_refl : V.betti x x (.refl _) = 1 := by
  simpa using V.betti_loc x x (.refl _)

lemma betti_trans (γ : PathQ (H.loc x) (H.loc y)) (δ : PathQ (H.loc y) (H.loc z)) :
    V.betti x z (γ.trans δ) = V.betti y z δ * V.betti x y γ := by
  apply faithful (p := p)
  rw [map_mul, map_betti, map_betti, map_betti, H.sail_trans, V.tr_trans]

lemma betti_symm (γ : PathQ (H.loc x) (H.loc y)) :
    V.betti y x γ.symm = (V.betti x y γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← V.betti_trans, Path.Homotopic.Quotient.trans_symm,
    V.betti_refl])

lemma betti_shift (x' y' : H.Mark)
    (e : H.loc x = H.loc x') (d : H.loc y = H.loc y')
    (γ : PathQ (H.loc x) (H.loc y)) (δ : PathQ (H.loc x') (H.loc y')) (h : γ ≍ δ) :
    V.shift y y' d * V.betti x y γ = V.betti x' y' δ * V.shift x x' e := by
  apply faithful (p := p)
  rw [map_mul, map_mul, map_betti, map_betti, ← V.tr_dock, ← V.tr_dock, ← V.tr_trans,
    ← V.tr_trans, Hall.sail_dock e d _ _ h]

lemma betti_lift (γ : PathQ x y) (δ : PathQ (H.loc x) (H.loc z))
    (e : H.loc y = H.loc z) (h : γ.map H.loc ≍ δ) :
    V.betti x z δ = V.shift y z e := by
  simpa using (V.betti_shift x y x z rfl e _ _ h).symm

lemma pull_betti (f : Pass J H) (x y : J.Mark)
    (γ : PathQ (J.loc x) (J.loc y))
    (δ : PathQ (H.loc (f.lift x)) (H.loc (f.lift y))) (h : γ.map f.pt ≍ δ) :
    (V.pull f).betti x y γ = V.betti (f.lift x) (f.lift y) δ := by
  apply faithful (p := p)
  rw [map_betti, pull_tr, map_betti]
  have aux {a b : H.Pt} (e : f.pt (J.loc x) = a) (d : f.pt (J.loc y) = b)
      (δ : PathQ a b) (h : γ.map f.pt ≍ δ) : f.send e d (J.sail γ) = H.sail δ := by
    subst a b
    rw [f.send_sail, eq_of_heq h]
  rw [Pass.sendLift, aux _ _ _ h]

lemma tool_betti {k : Type} [DecidableEq k] [Fintype k] (t : Tool n m k)
    (V : ArithmeticSystem p H n) (W : ArithmeticSystem p H m) (x y : H.Mark)
    (γ : PathQ (H.loc x) (H.loc y)) :
    (t.rod V W).betti x y γ = t.mul (V.betti x y γ, W.betti x y γ) := rfl

variable (W : ArithmeticSystem p H m)

@[simp] lemma sum_betti (γ : PathQ (H.loc x) (H.loc y)) :
    (V.sum W).betti x y γ = glSum (V.betti x y γ, W.betti x y γ) := rfl

@[simp] lemma tensor_betti (γ : PathQ (H.loc x) (H.loc y)) :
    (V.tensor W).betti x y γ = glTens (V.betti x y γ, W.betti x y γ) := rfl

@[simp] lemma dual_betti (γ : PathQ (H.loc x) (H.loc y)) :
    V.dual.betti x y γ = glDual (V.betti x y γ) := rfl

end

end ArithmeticSystem

/-! ## Generating sections at the auxiliary point -/

@[expose] public section

namespace HodgeSystem

/-- An integral Hodge vector as a section. -/
structure Keeps (V : HodgeSystem p H n) (v : n → ℤ) : Prop where
  invariant (x y e) : (V.shift x y e).val *ᵥ (fun i => (v i : ℚ)) = fun i => (v i : ℚ)
  hodge (x : H.Mark) : (V.fiber x).IsHodge (fun i => (v i : ℂ))

/-- As `Keeps`, but arithmetic as well. -/
structure Guards (V : HodgeSystem p H n) (v : n → ℤ) : Prop where
  invariant (x y r) : (V.tr x y r).val *ᵥ (fun i => (v i : ℚ_[p])) = fun i => (v i : ℚ_[p])
  hodge (x : H.Mark) : (V.fiber x).IsHodge (fun i => (v i : ℂ))

variable {V : HodgeSystem p H n} {v : n → ℤ}

lemma Keeps.pull (h : V.Keeps v) (f : Pass J H) : (V.pull f).Keeps v where
  invariant _ _ e := h.invariant _ _ (f.overlaps e)
  hodge x := h.hodge (f.lift x)

lemma Guards.pull (h : V.Guards v) (f : Pass J H) : (V.pull f).Guards v where
  invariant x y r := h.invariant _ _ (f.sendLift x y r)
  hodge x := h.hodge (f.lift x)

lemma Guards.keeps (h : V.Guards v) : V.Keeps v where
  invariant x y e := by
    have t := h.invariant _ _ (H.dock e)
    rw [V.tr_dock] at t
    funext i
    apply (algebraMap ℚ ℚ_[p]).injective
    simpa [mulVec, dotProduct] using congrFun t i
  hodge := h.hodge

end HodgeSystem

namespace Cage

variable (C : Cage H)

/-- Lift of the auxiliary section through the chosen base markings. -/
def gate : Pass H C.W := C.originHom_anchored.exists_pointed.choose

@[simp] lemma gate_toHom : C.gate.toHom = C.originHom :=
  C.originHom_anchored.exists_pointed.choose_spec.1

@[simp] lemma gate_zero : C.gate.lift H.zero = C.W.zero :=
  C.originHom_anchored.exists_pointed.choose_spec.2

/-- Path in one punctured-line fiber. -/
def InFiber {x y : C.W.Pt} (γ : Path x y) : Prop :=
  ∀ t, C.baseHom.pt (γ t) = C.baseHom.pt x

/-- Punctured-line monodromies. -/
def Orbit (V : ArithmeticSystem p C.W n) (x : C.W.Mark) (g : GL n ℚ) : Prop :=
  ∃ γ : Path (C.W.loc x) (C.W.loc x), C.InFiber γ ∧ V.betti x x (.mk γ) = g

/-- A set of integral vectors generates by monodromy. -/
def GeneratesByMonodromy (V : ArithmeticSystem p C.W n) (x : C.W.Mark) (S : Set (n → ℤ)) : Prop :=
  Submodule.span ℚ {w | ∃ v ∈ S, ∃ g, C.Orbit V x g ∧ g.val *ᵥ (fun i => (v i : ℚ)) = w} = ⊤

/-- Generating Hodge sections (without the arithmetic constraint). -/
def Displays (V : HodgeSystem p C.W n) : Prop :=
  ∀ x, C.GeneratesByMonodromy V.toArithmeticSystem (C.gate.lift x) {v | (V.pull C.gate).Keeps v}

/-- Generating Hodge sections with arithmetic constraint. -/
def Generates (V : HodgeSystem p C.W n) : Prop :=
  ∀ x, C.GeneratesByMonodromy V.toArithmeticSystem (C.gate.lift x) {v | (V.pull C.gate).Guards v}

variable {C}

lemma GeneratesByMonodromy.mono {V : ArithmeticSystem p C.W n} {x : C.W.Mark} {S S' : Set (n → ℤ)}
    (h : C.GeneratesByMonodromy V x S) (e : S ⊆ S') : C.GeneratesByMonodromy V x S' :=
  top_unique (h.ge.trans (Submodule.span_mono (by
    rintro _ ⟨v, hv, a⟩; exact ⟨v, e hv, a⟩)))

lemma Generates.displays {V : HodgeSystem p C.W n} (h : C.Generates V) :
    C.Displays V := fun x =>
  (h x).mono (fun _ => HodgeSystem.Guards.keeps)

variable {V : ArithmeticSystem p C.W n} {x : C.W.Mark}

/-- Equivalently: a path within the fiber upstairs; shift at the end. -/
lemma orbit_iff_mark {g : GL n ℚ} :
    C.Orbit V x g ↔ ∃ (y : C.W.Mark) (e : C.W.loc y = C.W.loc x) (γ : Path x y),
      V.shift y x e = g ∧ ∀ t, C.baseHom.pt (C.W.loc (γ t)) = C.baseHom.pt (C.W.loc x) := by
  constructor
  · rintro ⟨γ, h, rfl⟩
    let l := C.W.covering.liftPath γ x γ.source
    have e (t) : C.W.loc (l t) = γ t :=
      congrFun (C.W.covering.liftPath_lifts γ x γ.source) t
    refine ⟨l 1, (e 1).trans γ.target, ⟨l, C.W.covering.liftPath_zero .., rfl⟩, rfl, fun t => ?_⟩
    exact (congrArg C.baseHom.pt (e t)).trans (h t)
  · rintro ⟨y, e, γ, rfl, h⟩
    refine ⟨(γ.map C.W.loc.continuous).cast rfl e.symm, h,
      V.betti_lift x y x (.mk γ) _ e ?_⟩
    rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]
    exact (Path.Homotopic.Quotient.cast_heq ..).symm

lemma InFiber.endpoint {a b : C.W.Pt} {γ : Path a b} (h : C.InFiber γ) :
    C.baseHom.pt b = C.baseHom.pt a :=
  (congrArg C.baseHom.pt γ.target).symm.trans (h 1)

lemma InFiber.symm {a b : C.W.Pt} {γ : Path a b} (h : C.InFiber γ) :
    C.InFiber γ.symm := fun _ => (h _).trans h.endpoint.symm

lemma InFiber.trans {a b c : C.W.Pt} {γ : Path a b} {δ : Path b c}
    (h : C.InFiber γ) (k : C.InFiber δ) : C.InFiber (γ.trans δ) := by
  intro t
  rcases Set.mem_union _ _ _ |>.mp
    ((γ.trans_range δ).le (Set.mem_range_self t)) with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]; exact h _
  · rw [← hu]; exact (k _).trans h.endpoint

lemma orbit_one : C.Orbit V x 1 :=
  ⟨.refl _, fun _ => rfl, V.betti_refl x⟩

lemma Orbit.inv {g : GL n ℚ} (h : C.Orbit V x g) : C.Orbit V x g⁻¹ := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨γ.symm, hγ.symm, V.betti_symm x x (.mk γ)⟩

lemma Orbit.mul {g g' : GL n ℚ} (h : C.Orbit V x g) (h' : C.Orbit V x g') :
    C.Orbit V x (g * g') := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨δ, hδ, rfl⟩ := h'
  exact ⟨δ.trans γ, hδ.trans hγ, V.betti_trans x x x (.mk δ) (.mk γ)⟩

lemma Orbit.conj {g : GL n ℚ} (h : C.Orbit V x g) {y : C.W.Mark}
    (e : C.W.loc x = C.W.loc y) :
    C.Orbit V y (V.shift x y e * g * (V.shift x y e)⁻¹) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  refine ⟨γ.cast e.symm e.symm, fun t => (hγ t).trans (congrArg C.baseHom.pt e), ?_⟩
  rw [Path.Homotopic.Quotient.mk_cast, V.betti_shift x x y y e e (.mk γ) _
    (Path.Homotopic.Quotient.cast_heq e.symm e.symm).symm, mul_inv_cancel_right]

end Cage

end

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
