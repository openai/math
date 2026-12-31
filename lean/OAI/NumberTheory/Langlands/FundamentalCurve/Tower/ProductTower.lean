module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System
public import OAI.NumberTheory.Langlands.WireSys.RightAct.Family

/-!
# Products in a tower

Shared names for the canonical product family of the completed unary action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
  {I J J' : Type} [Finite I] [Finite J] [Finite J'] {X : B.R.N}

/-- Unary system (completed). -/
abbrev unary := T.D.sub.sys

/-- The chosen product family. -/
abbrev product := T.D.action.products

/-- The system on axis set J. -/
abbrev prod (J : Type) [Finite J] := T.product.D J

/-- Embedding of an axis. -/
def axis (j : J) : T.unary.Emb (T.prod J) := T.product.axis j

/-- Unbundled input, need not belong to the unary system (dummy ⊥ then). -/
def enter (j : J) (p : B.R.wires.pred X) : (T.prod J).pred X := by
  classical
  exact if h : T.D.sub.mem p then T.axis j ⟨p,h⟩ else ⊥

theorem enter_of_mem (j : J) {p : B.R.wires.pred X} (hp : T.D.sub.mem p) :
    T.enter j p = T.axis j ⟨p,hp⟩ := dite_eq_left hp

@[simp] theorem enter_incl (j : J) (p : T.unary.pred X) :
    T.enter j (T.D.sub.incl p) = T.axis j p :=
  T.enter_of_mem _ (T.D.sub.incl_mem _)

/-- Change of indices. -/
def reindex (f : I ↪ J) : (T.prod I).Emb (T.prod J) :=
  T.product.reindex f

@[simp] theorem reindex_refl : T.reindex (.refl I) = .id _ :=
  T.product.reindex_refl _

theorem reindex_trans (f : I ↪ J) (g : J ↪ J') :
    T.reindex (f.trans g) = (T.reindex g).comp (T.reindex f) :=
  T.product.reindex_trans _ _

@[simp] theorem reindex_axis (f : I ↪ J) (i : I) (p : T.unary.pred X) :
    T.reindex f (T.axis i p) = T.axis (f i) p :=
  T.product.reindex_axis f i p

/-- Independent motion on the axes. -/
def action (J : Type) [Finite J] : (T.prod J).RightAct (J → T.Z) :=
  T.product.action J

/-- `(T.action J).act`. -/
abbrev act := (T.action J).act

theorem act_reindex (z : J → T.Z) (f : I ↪ J) (p : (T.prod I).pred X) :
    T.act z (T.reindex f p) = T.reindex f (T.act (z ∘ f) p) :=
  T.product.act_reindex f z p

open Classical in
/-- Motion group inclusion into a product, acting just at axis `y`. -/
def here {J : Type} (y : J) : T.Z →ₜ* (J → T.Z) where
  toFun z i := if i = y then z else 1
  map_one' := funext fun _ => by simp
  map_mul' z z' := funext fun i => by by_cases h : i = y <;> simp [h]
  continuous_toFun := continuous_pi fun i => by
    by_cases h : i = y
    · simpa only [ite_eq_left h] using continuous_id' (X := T.Z)
    · simp only [ite_eq_right h]; exact continuous_const

omit [Finite J] [B.R.NeutralTensor] in
@[simp] theorem here_self (y : J) (z) : T.here y z y = z := ite_eq_left rfl

omit [Finite J] [B.R.NeutralTensor] in
@[simp] theorem here_ne {i y : J} (h : i ≠ y) (z) : T.here y z i = 1 := ite_eq_right h

/-- Single-axis action. -/
def actionAt (y : J) : (T.prod J).RightAct T.Z :=
  (T.action J).comp (T.here y).toMonoidHom

abbrev actAt (y : J) := (T.actionAt y).act

theorem actAt_eq (y : J) (z) : T.actAt y z = T.act (T.here y z) := rfl

theorem actAt_reindex (f : I ↪ J) (i : I) (z) (p : (T.prod I).pred X) :
    T.actAt (f i) z (T.reindex f p) = T.reindex f (T.actAt i z p) := by
  have h : (T.here (f i) z) ∘ f = T.here i z := by
    funext i'
    by_cases he : i' = i
    · simp [he]
    · simp [he, f.injective.ne he]
  rw [actAt_eq, act_reindex, h, actAt_eq]

theorem actAt_reindex_of_notMem (f : I ↪ J) {y : J} (hy : y ∉ Set.range f) (z)
    (p : (T.prod I).pred X) :
    T.actAt y z (T.reindex f p) = T.reindex f p := by
  have h : (T.here y z) ∘ f = 1 :=
    funext fun i => T.here_ne (fun he => hy ⟨i,he⟩) _
  rw [actAt_eq, act_reindex, h, act, RightAct.act_one, Emb.id_app]

/-- The part constant in one axis. -/
def const (y : J) : (T.prod J).Sub :=
  (T.actionAt y).fix Set.univ

theorem mem_const {y : J} {p : (T.prod J).pred X} :
    (T.const y).mem p ↔ ∀ z, T.actAt y z p = p :=
  (RightAct.mem_fix _).trans (by simp only [Set.mem_univ, true_implies])

/-- Restrict the level in one axis. -/
def stage (y : J) (L : T.Level) : (T.prod J).Sub :=
  (T.actionAt y).fix ((fun k => (1,k)) '' (L.kernel : Set _))

theorem mem_stage {y : J} {L : T.Level} {p : (T.prod J).pred X} :
    (T.stage y L).mem p ↔ ∀ k ∈ L.kernel, T.actAt y (1,k) p = p :=
  (RightAct.mem_fix _).trans Set.forall_mem_image

theorem stage_mono (y : J) : Monotone (T.stage y) :=
  fun _ _ h _ _ hp => T.mem_stage.mpr fun _ hk =>
    T.mem_stage.mp hp _ (Level.kernel_anti h hk)

@[simp] theorem stage_full (y : J) : T.stage y .full = ⊤ :=
  top_unique fun _ _ _ => T.mem_stage.mpr fun k hk => by
    obtain rfl : k = 1 := hk
    exact RightAct.act_one_app ..

theorem const_le_stage (y : J) (L : T.Level) : T.const y ≤ T.stage y L :=
  fun _ _ hp => T.mem_stage.mpr fun _ _ => T.mem_const.mp hp _

/-- Restrict many axes. -/
def stages (L : J → T.Level) : (T.prod J).Sub :=
  ⨅ j, T.stage j (L j)

theorem mem_stages {L : J → T.Level} {p : (T.prod J).pred X} :
    (T.stages L).mem p ↔ ∀ j, (T.stage j (L j)).mem p :=
  Sub.mem_iInf

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
