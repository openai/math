module

public import Mathlib.LinearAlgebra.BilinearMap

public import OAI.NumberTheory.Langlands.Hyper.Trial
public import OAI.NumberTheory.Langlands.Hyper.Grade.Limited

/-!
# Generators lifting a family of probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {L : Type} [AddCommGroup L] [Module k L]

/-- A graded family of probes to the same label space. The testing index is
a graded vector space `F`; a probe `b q f` pairs each degree of the label generator
space `Q` with its own degree of test arguments. -/
structure Family (k : Type) [Field k] (Q F L : Type)
    [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
    [AddCommGroup L] [Module k L] where
  gr : Grade k Q
  args : Grade k F
  b : Q →ₗ[k] F →ₗ[k] L
  balance (t q f) : b (gr.scale t q) f = b q (args.scale t f)

namespace Family

variable
  {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  (P : Family k Q F L) (T : Trial k C L)

lemma single_b {j q} (hq : P.gr.Homog j q) :
    P.args.Single j (P.b q) := by
  intro t f; rw [← P.balance,hq,map_smul]; rfl

lemma limited_b [CharZero k] (q) : P.args.Limited (P.b q) := by
  induction q using P.gr.induction with
  | homog _ _ hq => exact (P.single_b hq).limited
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

/-- Lifted generators. The grading on lifts uses *precomposition* by scaling on probes.
The finite-support condition gives finite sums across degrees; within an individual
degree there is no restriction apart from linearity. All constructions at presheaf level. -/
def packets (X) : Submodule k (Q × P.args.finDual (T.M.obj X)) where
  carrier := {x | ∀ f, T.p X (x.2.val f) = P.b x.1 f}
  zero_mem' f := by simp
  add_mem' := by
    intro x y hx hy f; simp [hx f,hy f]
  smul_mem' := by
    intro c x hx f; simp [hx f]

def packetGr [CharZero k] (X) : Grade k (P.packets T X) :=
  (P.gr.prod (P.args.finDualGr _)).sub _ (by
    intro t x hx f
    rw [Grade.prod_scale,P.balance]
    exact hx _)

variable {X Y Z : C}

/-- Label projection. -/
def label : P.packets T X →ₗ[k] Q :=
  (LinearMap.fst ..).comp (P.packets T X).subtype

/-- The probe lifts. -/
def valF : P.packets T X →ₗ[k] F →ₗ[k] T.M.obj X :=
  (P.args.finDual _).subtype.comp ((LinearMap.snd ..).comp (P.packets T X).subtype)

lemma limited_valF (x : P.packets T X) : P.args.Limited (P.valF T x) := x.val.2.prop

lemma lift (x : P.packets T X) (f) : T.p X (P.valF T x f) = P.b (P.label T x) f :=
  x.prop f

lemma packets_ext {x y : P.packets T X} (e : P.label T x = P.label T y)
    (h : ∀ f, P.valF T x f = P.valF T y f) : x = y :=
  Subtype.ext (Prod.ext e (Subtype.ext (LinearMap.ext h)))

section
variable {V : Type*} [AddCommGroup V] [Module k V]
  {σ : k →+* k}
  (q : V →ₛₗ[σ] Q)
  (v : V →ₛₗ[σ] F →ₗ[k] T.M.obj X)
  (lim : ∀ x, P.args.Limited (v x))
  (lifts : ∀ x f, T.p X (v x f) = P.b (q x) f)

include lim lifts in
/-- Packet constructor. -/
def build : V →ₛₗ[σ] P.packets T X where
  toFun x := ⟨(q x,⟨v x,lim x⟩),lifts x⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add q x y) (Subtype.ext (map_add v x y)))
  map_smul' c x := Subtype.ext (Prod.ext (map_smulₛₗ q c x) (Subtype.ext (map_smulₛₗ v c x)))

@[simp] lemma label_build (x) : P.label T (P.build T q v lim lifts x) = q x := rfl

@[simp] lemma valF_build (x) : P.valF T (P.build T q v lim lifts x) = v x := rfl

end

def res (u : X ⟶ Y) : P.packets T Y →ₗ[k] P.packets T X :=
  P.build T (P.label T) ((P.valF T).compr₂ (T.M.res u))
    (fun x => (P.limited_valF T x).post _)
    (fun x f => (T.natural u _).trans (P.lift T x f))

@[simp] lemma label_res (u : X ⟶ Y) (x) :
    P.label T (P.res T u x) = P.label T x := rfl

@[simp] lemma valF_res (u : X ⟶ Y) (x f) :
    P.valF T (P.res T u x) f = T.M.res u (P.valF T x f) := rfl

abbrev sys : Sys k C where
  obj X := P.packets T X
  res := P.res T
  res_id _ := LinearMap.ext fun _ => P.packets_ext T rfl fun _ => by simp
  res_comp u v _ := P.packets_ext T rfl fun _ => by simp

/-- Joint kernel over a given weight-zero submodule. -/
def ker (W : Submodule k L) : Submodule k Q where
  carrier := {q | ∀ f, P.b q f ∈ W}
  zero_mem' _ := by simp
  add_mem' := by
    intro x y hx hy f; rw [map_add,LinearMap.add_apply]; exact W.add_mem (hx f) (hy f)
  smul_mem' := by
    intro c x hx f; rw [map_smul,LinearMap.smul_apply]; exact W.smul_mem _ (hx f)

lemma ker_stable (W) : ∀ t, ∀ x ∈ P.ker W, P.gr.scale t x ∈ P.ker W :=
  fun _ _ h _ => by rw [P.balance]; exact h _

variable [CharZero k]

lemma label_degree (X) : (P.packetGr T X).Degree P.gr 0 (P.label T) :=
  Grade.degree_zero_iff.mpr fun _ _ => rfl

lemma label_scale (t) (x : P.packets T X) :
    P.label T ((P.packetGr T X).scale t x) = P.gr.scale t (P.label T x) := rfl

lemma valF_scale (t) (x : P.packets T X) (f) :
    P.valF T ((P.packetGr T X).scale t x) f = P.valF T x (P.args.scale t f) := rfl

lemma res_degree (u : X ⟶ Y) :
    (P.packetGr T Y).Degree (P.packetGr T X) 0 (P.res T u) :=
  Grade.degree_zero_iff.mpr fun _ _ => rfl

lemma packet_homog {i x} :
    (P.packetGr T X).Homog i x ↔
      P.gr.Homog i (P.label T x) ∧ P.args.Single i (P.valF T x) := by
  constructor
  · intro hx
    exact ⟨(P.label_degree T X).pres hx,
      fun t f => by rw [← P.valF_scale T, hx,map_smul]; rfl⟩
  · rintro ⟨hq,hv⟩ t
    refine P.packets_ext T (by rw [label_scale,map_smul,hq]) ?_
    intro f; rw [valF_scale,map_smul,hv]; rfl

end Family
end OAI.NumberTheory.Langlands.Hyper
