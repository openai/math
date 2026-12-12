module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PureHom
public import OAI.NumberTheory.Transcendence.Groups.RSys.Gen
import OAI.NumberTheory.Transcendence.Shared.FilterAverage

/-!
# Infinitesimal freedom of the regulator vectors

We set up the linear algebra for the following argument.

On a packet, the infinitesimal weight operator is
`[w*I, −w*u; 0, 0]`. Taking a ℚ-linear map φ on the coefficients,
with φ(1) = 0, gives a pure translation in the Lie algebra of the group.
By period genericity this can be realized by a derivation D of ℂ, normalized
to give D(u) = φ(u) and killing the pure periods. It can be realized in
parallel on all packets of the same weight.

Acting further by a torus operator or jump gives D' with D'(u) = g·φ(u).
Thus the movement space φ(u) is stable under the pure actions (use D'
as the new functional). Consequently we have linear algebra of joint
movement: using simplicity on the pure systems we will get independent
movement of the regulator vectors in exact packets. Then we'll understand
arbitrary packets in terms of exact ones by constraining their movement.

This file takes existence of derivations etc. as input and does the
linear algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Movement

open Groups Matrix
open Function (Surjective)

def moves : Submodule ℂ (ℂ →ₗ[ℚ] ℂ) where
  carrier := {φ | φ 1 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x 1 + y 1 = 0
    rw [show x 1 = 0 from hx, zero_add]
    exact hy
  smul_mem' c x hx := by
    change c * x 1 = 0
    exact mul_eq_zero_of_right _ hx

/-- Allowable functionals as movements. -/
abbrev Move := (moves : Type)

def twistMove (σ : GalC) (φ : Move) : Move :=
  let s : Gal(ℂ/ℚ) := { σ with commutes' := Fixes.rat σ }
  ⟨s.toLinearMap.comp φ.val, show s (φ.val 1) = 0 by
    rw [show φ.val 1 = 0 from φ.prop, map_zero]⟩

/-- A Galois difference is one particular movement. -/
def delta (σ : GalC) : Move :=
  let s : Gal(ℂ/ℚ) := { σ with commutes' := Fixes.rat σ }
  ⟨s.toLinearMap - LinearMap.id, show s 1 - 1 = 0 by rw [map_one, sub_self]⟩

variable {n m : Type}

def ev (u : n → ℂ) : Move →ₗ[ℂ] (n → ℂ) where
  toFun φ i := φ.val (u i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ev_apply (u : n → ℂ) (φ : Move) (i : n) : ev u φ i = φ.val (u i) := rfl

lemma ev_delta (u : n → ℂ) (σ : GalC) : ev u (delta σ) = twist σ u - u := rfl

lemma ev_twistMove (u : n → ℂ) (σ : GalC) (φ : Move) :
    ev u (twistMove σ φ) = twist σ (ev u φ) := rfl

abbrev GenAction (K : IntermediateField ℚ ℂ) := RSys.Gen K HT → Move → Move

variable {K : IntermediateField ℚ ℂ} {a : GenAction K}

variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Compatible action: applying the pure operator g to the movement φ(u)
equals the movement by a modified functional. -/
def Allows (a : GenAction K) (V : RSys K HT n) (u : n → ℂ) : Prop :=
  ∀ i φ, ev u (a i φ) = (V.gen i).val *ᵥ ev u φ

structure Stable (a : GenAction K) (s : Submodule ℂ Move) : Prop where
  action (i) {φ} : φ ∈ s → a i φ ∈ s
  twist_mem (σ) {φ} : φ ∈ s → twistMove σ φ ∈ s

lemma stable_top : Stable a ⊤ := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩

variable {s : Submodule ℂ Move}
variable {V : RSys K HT n} {u : n → ℂ} {W : RSys K HT m} {v : m → ℂ}

lemma Stable.inf_ker (hs : Stable a s) (hu : Allows a V u) :
    Stable a (s ⊓ LinearMap.ker (ev u)) := by
  constructor
  · rintro i φ ⟨h1, h2⟩
    change ev u φ = 0 at h2
    exact ⟨hs.action i h1, LinearMap.mem_ker.mpr (by rw [hu, h2, mulVec_zero])⟩
  · rintro σ φ ⟨h1, h2⟩
    change ev u φ = 0 at h2
    exact ⟨hs.twist_mem σ h1, LinearMap.mem_ker.mpr (by rw [ev_twistMove, h2, twist_zero])⟩

lemma Stable.isSub (hs : Stable a s) (hu : Allows a V u) :
    V.IsSub (s.map (ev u)) where
  defined := by
    rintro σ _ _ ⟨φ, hφ, rfl⟩
    exact ⟨twistMove σ φ, hs.twist_mem σ hφ, rfl⟩
  stable t := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨_, hs.action (.inl t) hφ, hu (.inl t) φ⟩
  defined_dR := by
    rintro σ hσ _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, hs.action (.inr ⟨σ,hσ⟩) (hs.twist_mem σ hφ), rfl⟩, ?_⟩
    rw [hu, ev_twistMove, RSys.gen_inr]
    change V.P.val *ᵥ ((V.jump σ).val *ᵥ _) = twist σ (V.P.val *ᵥ ev u φ)
    rw [mulVec_mulVec, ← Units.val_mul, V.P_mul_jump, twist_matrix_mulVec]
    rfl

def Free {n : Type} (s : Submodule ℂ Move) (u : n → ℂ) : Prop :=
  ∀ x, ∃ φ ∈ s, ev u φ = x

lemma Stable.transfer (hs : Stable a s) (hu : Allows a V u) (hv : Allows a W v)
    (hf : Free s u) (h : ∀ φ ∈ s, ev u φ = 0 → ev v φ = 0) :
    ∃ F : Matrix m n ℂ, V.IsHom W F ∧ ∀ φ ∈ s, F *ᵥ ev u φ = ev v φ := by
  have hf' : Surjective ((ev u).comp s.subtype) := by
    intro x
    obtain ⟨φ, hs, he⟩ := hf x
    exact ⟨⟨φ, hs⟩, he⟩
  obtain ⟨F, hF⟩ := factorVec _ ((ev v).comp s.subtype) hf' (fun (x : s) => h _ x.property)
  have e (φ) (hφ : φ ∈ s) : F *ᵥ ev u φ = ev v φ := hF ⟨_, hφ⟩
  have comm (i) : F * (V.gen i).val = (W.gen i).val * F := by
    refine Matrix.mulVec_injective (funext fun x => ?_)
    obtain ⟨φ, hφ, rfl⟩ := hf x
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hu, e _ (hs.action i hφ), hv, e _ hφ]
  have rat : IsRationalPoint ℚ F := by
    intro σ _
    refine Matrix.mulVec_injective (funext fun x => ?_)
    obtain ⟨y, rfl⟩ := twist_surjective σ x
    obtain ⟨φ, hφ, rfl⟩ := hf y
    rw [← twist_matrix_mulVec, e _ hφ, ← ev_twistMove, ← ev_twistMove, e _ (hs.twist_mem σ hφ)]
  refine ⟨F, ⟨rat, ?_, fun t => comm (.inl t)⟩, e⟩
  intro σ hσ
  have cj : F * (V.jump σ).val = (W.jump σ).val * F := comm (.inr ⟨_, hσ⟩)
  rw [RSys.dR, twist_matrix_mul, twist_matrix_mul, rat σ (.rat _)]
  change (twist σ W.P).val * F * (twist σ V.P⁻¹).val = _
  rw [twist_inv, ← V.P_mul_jump, ← W.P_mul_jump, Units.val_mul,
    Matrix.mul_assoc W.P.val, ← cj, ← Matrix.mul_assoc W.P.val, _root_.mul_inv_rev,
    Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V.jump σ).val, Units.mul_inv, Matrix.one_mul]

def Simple (V : RSys K HT n) : Prop :=
  ∀ S, V.IsSub S → S = ⊥ ∨ S = ⊤

lemma Stable.free_or_dead (hs : Stable a s) (hu : Allows a V u) (hsim : Simple V) :
    Free s u ∨ ∀ φ ∈ s, ev u φ = 0 := by
  rcases hsim _ (hs.isSub hu) with h|h
  · right
    intro φ hφ
    have hx : ev u φ ∈ s.map (ev u) := ⟨φ, hφ, rfl⟩
    rwa [h] at hx
  · left
    intro x
    change x ∈ s.map (ev u)
    rw [h]
    trivial

lemma free_top (hu : Allows a V u) (hsim : Simple V) (hir : ¬ IsRationalPoint ℚ u) :
    Free ⊤ u :=
  (stable_top.free_or_dead hu hsim).resolve_right fun h =>
    hir fun σ _ => sub_eq_zero.mp ((ev_delta ..).symm.trans (h (delta σ) trivial))

lemma Stable.free_inf_ker (hs : Stable a s) (hu : Allows a V u) (hv : Allows a W v)
    (hfu : Free s u) (hfv : Free s v) (hsim : Simple W)
    (hn : ∀ F, V.IsHom W F → F = 0) :
    Free (s ⊓ LinearMap.ker (ev u)) v := by
  rcases (hs.inf_ker hu).free_or_dead hv hsim with h|h
  · exact h
  · obtain ⟨F, hF, e⟩ := hs.transfer hu hv hfu (fun φ hp hz => h φ ⟨hp,hz⟩)
    intro x
    obtain ⟨φ, hp, rfl⟩ := hfv x
    refine ⟨0, zero_mem _, ?_⟩
    rw [← e _ hp, hn _ hF, zero_mulVec, map_zero]

lemma simultaneous_finite
    {ι : Type} {d : ι → Type} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (V : ∀ i, RSys K HT (d i)) (u : ∀ i, d i → ℂ)
    (allows : ∀ i, Allows a (V i) (u i))
    (simple : ∀ i, Simple (V i))
    (apart : ∀ i j, i ≠ j → ∀ F, (V i).IsHom (V j) F → F = 0)
    (b : Finset ι)
    (hs : Stable a s) (free : ∀ i ∈ b, Free s (u i)) (x : ∀ i, d i → ℂ) :
    ∃ φ ∈ s, ∀ i ∈ b, ev (u i) φ = x i := by
  classical
  induction b using Finset.induction_on generalizing s x with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert i b hi ih =>
    have hi' := free i (Finset.mem_insert_self ..)
    obtain ⟨φ, hp, he⟩ := hi' (x i)
    obtain ⟨ψ, ⟨hq, hz⟩, he'⟩ := ih (hs.inf_ker (allows i))
      (fun j hj => hs.free_inf_ker (allows i) (allows j) hi'
        (free j (Finset.mem_insert_of_mem hj)) (simple j) (apart i j (ne_of_mem_of_not_mem hj hi).symm))
      (fun j => x j - ev (u j) φ)
    refine ⟨ψ + φ, add_mem hq hp, ?_⟩
    change ev (u i) ψ = 0 at hz
    intro j hj
    rw [map_add]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [hz, he, zero_add]
    · rw [he' j hj, sub_add_cancel]

open Filter in
lemma simultaneous
    {ι : Type} {d : ι → Type} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (V : ∀ i, RSys K HT (d i)) (u : ∀ i, d i → ℂ)
    (allows : ∀ i, Allows a (V i) (u i))
    (simple : ∀ i, Simple (V i))
    (apart : ∀ i j, i ≠ j → ∀ F, (V i).IsHom (V j) F → F = 0)
    (hir : ∀ i, ¬ IsRationalPoint ℚ (u i))
    (x : ∀ i, d i → ℂ) :
    ∃ φ, ∀ i, ev (u i) φ = x i := by
  classical
  choose φ _ he using fun b =>
    simultaneous_finite V u allows simple apart b stable_top
      (fun i _ => free_top (allows i) (simple i) (hir i)) x
  let avg : ℂ →ₗ[ℚ] ℂ :=
    ((filterAverage (atTop (α := Finset ι)) ℂ).restrictScalars ℚ).comp
      (LinearMap.pi fun b => (φ b).val)
  have hz : avg 1 = 0 := by
    change filterAverage atTop ℂ (fun b => (φ b).val 1) = 0
    exact filterAverage_eq _ _ (Eventually.of_forall fun b => (φ b).property)
  refine ⟨⟨avg, hz⟩, fun i => funext fun j => ?_⟩
  change filterAverage atTop ℂ (fun b => ev (u i) (φ b) j) = _
  refine filterAverage_eq _ _ ?_
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with b hb using
    congrFun (he b i (hb (by simp))) j

omit [DecidableEq n] in
lemma free_and_ker {v : n → ℂ} (hf : Free ⊤ u)
    (hk : ∀ φ, ev v φ = 0 → ev u φ = 0) :
    Free ⊤ v ∧ ∀ φ, ev u φ = 0 → ev v φ = 0 := by
  have sur : Surjective (ev u) := fun x => by
    obtain ⟨φ, -, e⟩ := hf x; exact ⟨φ,e⟩
  obtain ⟨r, hr⟩ := (ev u).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have e (x) : ev u (r x) = x := LinearMap.congr_fun hr x
  have hs : Surjective ((ev v).comp r) :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp
      (LinearMap.ker_eq_bot'.mpr fun x hx => (e x).symm.trans (hk _ hx)))
  constructor
  · intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨r x, trivial, hx⟩
  intro φ hφ
  obtain ⟨x, hx⟩ := hs (ev v φ)
  change ev v (r x) = ev v φ at hx
  have h := hk (r x - φ) (by rw [map_sub, hx, sub_self])
  rw [map_sub, e, hφ, sub_zero] at h
  rw [← hx, h, map_zero, map_zero]

lemma transfer_iso {W : RSys K HT n} {v : n → ℂ}
    (hu : Allows a V u) (hv : Allows a W v) (hf : Free ⊤ u)
    (hk : ∀ φ, ev v φ = 0 → ev u φ = 0) :
    ∃ F : GL n ℂ, V.IsHom W F.val ∧ IsRationalPoint ℚ (v - F.val *ᵥ u) ∧
      ∀ φ, F.val *ᵥ ev u φ = ev v φ := by
  obtain ⟨hs, hk'⟩ := free_and_ker hf hk
  obtain ⟨F, hF, e⟩ := stable_top.transfer hu hv hf (fun φ _ => hk' φ)
  have h : IsUnit F := by
    apply mulVec_injective_iff_isUnit.mp
    change Function.Injective F.mulVecLin
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    obtain ⟨φ, hp, rfl⟩ := hs y
    exact ⟨ev u φ, e φ hp⟩
  refine ⟨h.unit, hF, ?_, fun φ => e φ trivial⟩
  intro σ hσ
  change twist σ (v - F *ᵥ u) = v - F *ᵥ u
  specialize e (delta σ) trivial
  rw [ev_delta, ev_delta, mulVec_sub] at e
  rw [twist_sub, twist_matrix_mulVec, hF.rat σ hσ]
  exact (sub_eq_sub_iff_sub_eq_sub ..).mpr e.symm

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Movement
