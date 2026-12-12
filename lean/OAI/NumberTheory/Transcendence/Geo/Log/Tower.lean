module

public import OAI.NumberTheory.Transcendence.Geo.Log.OmegaBC
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Transitivity

Absolute forms on A and B, relative forms on B/A. We give the
transitivity exact sequence of modules of 1-forms, and show:
if absolute 1-forms base-change (A and B), then so do relative.
This works with any combination of relation types (PD, holomorphic
etc.). It is convenient to allow any equivalent presentation of
the relative forms; the predicate to check is `Tower`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Diff

open Function

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {P : Prelog A} {Q : Prelog B} {f : A →+* B}

/-- `D`, `E` are the theories of absolute forms; `F` presents
the relative forms on B over A, i.e. combines `E` with `rel φ`. -/
structure Tower (D : Diff P) (E F : Diff Q) (φ : P.Hom Q f) : Prop where
  abs : D.Allows E φ
  allows : E.Allows F (.id _)
  rel : (rel φ).Allows F (.id _)
  join : F.Allows (E.join (Diff.rel φ)) (.id _)

variable {D : Diff P} {E F : Diff Q} {φ : P.Hom Q f}

lemma tower_join (a : D.Allows E φ) :
    D.Tower E (E.join (rel φ)) φ :=
  ⟨a, join_left .., join_right .., Allows.id _⟩

lemma tower_rel (a : D.Allows E φ) (b : E.Allows (rel φ) (.id _)) :
    D.Tower E (rel φ) φ :=
  ⟨a, b, Allows.id _, join_right ..⟩

lemma tower_comp {R : Prelog C} {g : C →+* A} (φ : P.Hom Q f) (ψ : R.Hom P g) :
    (rel ψ).Tower (rel (φ.comp ψ)) (rel φ) φ :=
  tower_rel
    (allows_rel (fun _ => rel_dx _ _) (fun _ => rel_dlog _ _))
    (allows_rel (fun _ => rel_dx _ _) (fun _ => rel_dlog _ _))

lemma Allows.surjective_id (a : E.Allows F (.id _)) : Surjective a.omegaMap := by
  intro x
  induction x using omega_induction with
  | dx x => exact ⟨_, a.omegaMap_dx x⟩
  | dlog x => exact ⟨_, a.omegaMap_dlog x⟩
  | add _ _ h k =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := k
    exact ⟨_, map_add a.omegaMap x y⟩
  | smul b _ h =>
    obtain ⟨x,rfl⟩ := h
    exact ⟨_, _root_.map_smul a.omegaMap b x⟩

namespace Tower

variable (t : D.Tower E F φ)

include t

lemma dx (x) : F.dx (f x) = 0 :=
  t.rel.const ⟨_,rfl⟩

lemma dlog (x) : F.dlog (φ.map x) = 0 :=
  t.rel.logConst ⟨_,rfl⟩

lemma zero (x) : t.allows.omegaMap (t.abs.omegaMap x) = 0 := by
  have h : t.allows.omegaMap.comp t.abs.omegaMap = 0 :=
    omega_ext (by simp [t.dx]) (by simp [t.dlog])
  exact DFunLike.congr_fun h x

lemma surjective : Surjective t.allows.omegaMap := t.allows.surjective_id

variable {N : Type*} [AddCommGroup N] [Module C N] {g : B →+* C}
variable {δ : B → N} {τ : Q.M → N}

lemma deriv (d : E.IsDeriv g δ τ) (h : ∀ x, δ (f x) = 0)
    (k : ∀ x, τ (φ.map x) = 0) : F.IsDeriv g δ τ := by
  have d' : (E.join (Diff.rel φ)).IsDeriv g δ τ := { d with
    const := by rintro _ (a|⟨x,rfl⟩); exact d.const a; exact h x
    logConst := by rintro _ (a|⟨x,rfl⟩); exact d.logConst a; exact k x
    chain a := Or.elim a d.chain False.elim }
  exact d'.comp t.join

lemma lift (u : E.Omega →ₛₗ[g] N) (hu : ∀ x, u (t.abs.omegaMap x) = 0) :
    ∃ v : F.Omega →ₛₗ[g] N, ∀ x, v (t.allows.omegaMap x) = u x := by
  have d := t.deriv (E.isDeriv.map u)
    (fun x => by rw [← t.abs.omegaMap_dx]; exact hu _)
    (fun x => by rw [← t.abs.omegaMap_dlog]; exact hu _)
  have de : d.lift.comp t.allows.omegaMap = u :=
    omega_ext (by simp) (by simp)
  exact ⟨d.lift, DFunLike.congr_fun de⟩

lemma ker_le (u : E.Omega →ₛₗ[g] N) (hu : ∀ x, u (t.abs.omegaMap x) = 0) :
    t.allows.omegaMap.ker ≤ u.ker := by
  obtain ⟨v, hv⟩ := t.lift u hu
  intro x hx
  rw [LinearMap.mem_ker, ← hv, LinearMap.mem_ker.mp hx, map_zero]

lemma ker_le_iff (M : Submodule B E.Omega) :
    t.allows.omegaMap.ker ≤ M ↔ ∀ x, t.abs.omegaMap x ∈ M := by
  constructor
  · exact fun h x => h (LinearMap.mem_ker.mpr (t.zero x))
  · rw [← M.ker_mkQ]
    exact t.ker_le _

lemma ker_eq_span :
    t.allows.omegaMap.ker = Submodule.span B (Set.range t.abs.omegaMap) :=
  eq_of_forall_ge_iff fun M => by simp [t.ker_le_iff, Submodule.span_le, Set.subset_def]

lemma ker_line (x : D.Omega) (hx : ∀ y, ∃ a : A, a • x = y) :
    t.allows.omegaMap.ker = Submodule.span B {t.abs.omegaMap x} :=
  le_antisymm ((t.ker_le_iff _).mpr (fun y => by
    obtain ⟨a,rfl⟩ := hx y
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    ((Submodule.span_singleton_le_iff_mem ..).mpr (LinearMap.mem_ker.mpr (t.zero x)))

lemma line (x : D.Omega) (hx : ∀ y, ∃ a : A, a • x = y) (z : E.Omega) :
    t.allows.omegaMap z = 0 ↔ ∃ b : B, b • t.abs.omegaMap x = z := by
  rw [← LinearMap.mem_ker, t.ker_line x hx, Submodule.mem_span_singleton]

section

variable {A' B' : Type*} [CommRing A'] [CommRing B']
variable {P' : Prelog A'} {Q' : Prelog B'}
variable {f' : A' →+* B'} {D' : Diff P'} {E' F' : Diff Q'} {φ' : P'.Hom Q' f'}
variable {i : A →+* A'} {j : B →+* B'}
variable (t' : D'.Tower E' F' φ') (α : P.Hom P' i) {β : Q.Hom Q' j}
variable (sq : ∀ x, j (f x) = f' (i x)) (e : ∀ x, β.map (φ.map x) = φ'.map (α.map x))

include sq e t'

lemma square (h : E.Allows E' β) : F.Allows F' β :=
  (allows_join (t'.allows.comp h) (allows_rel
    (fun x => by change F'.dx (j (f x)) = _; rw [sq, t'.dx])
    (fun x => by change F'.dlog (β.map (φ.map x)) = _; rw [e, t'.dlog]))).comp t.join

variable {α}

lemma bc (h : E.OmegaBC E' β) (k : D.OmegaBC D' α) :
    F.OmegaBC F' β := by
  have a := t.square t' α sq e h.allows
  have top x : h.allows.omegaMap (t.abs.omegaMap x) = t'.abs.omegaMap (k.allows.omegaMap x) := by
    rw [← h.allows.omegaMap_comp, ← t'.abs.omegaMap_comp]
    exact Allows.omegaMap_congr _ _ (RingHom.ext sq) (MonoidHom.ext e) _
  have bot x : a.omegaMap (t.allows.omegaMap x) = t'.allows.omegaMap (h.allows.omegaMap x) :=
    (a.omegaMap_comp _ _).symm.trans (t'.allows.omegaMap_comp _ _)
  refine ⟨a, IsBC.of_lift_unique _ ?_⟩
  intro N _ _ u
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup B'
  obtain ⟨v,hv⟩ := h.bc.exists_lift (u.comp t.allows.omegaMap)
  have zero : v.comp t'.abs.omegaMap = 0 := by
    apply k.bc.ext
    intro x
    rw [LinearMap.comp_apply, ← top, hv, LinearMap.comp_apply, t.zero, map_zero]
    rfl
  obtain ⟨w,hw⟩ := t'.lift v (DFunLike.congr_fun zero)
  have lift x : w (a.omegaMap x) = u x := by
    obtain ⟨x,rfl⟩ := t.surjective x
    rw [bot, hw, hv]
    rfl
  refine ⟨w, lift, fun z hz => ?_⟩
  have eq : z.comp t'.allows.omegaMap = w.comp t'.allows.omegaMap := by
    apply h.bc.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← bot, lift]
    exact hz _
  ext x
  obtain ⟨x,rfl⟩ := t'.surjective x
  exact DFunLike.congr_fun eq x

end

/-- Comparison with unchanged base. -/
lemma bc_self {R : Prelog C} {φ' : Q.Hom R g} {E' F' : Diff R}
    (t' : D.Tower E' F' (φ'.comp φ)) (h : E.OmegaBC E' φ') :
    F.OmegaBC F' φ' := t.bc t' (fun _ => rfl) (fun _ => rfl) h (.id _)

end Tower
end OAI.NumberTheory.Transcendence.Diff
