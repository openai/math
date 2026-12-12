module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Growth
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Syntax
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Matrix
open scoped Kronecker
open OAI.NumberTheory.Transcendence.Schanuel.Presentation PeriodBounds

/-- Arithmetic gate on X, as a unit (including both directions). -/
abbrev Air (J K X : Type) [Field K] [DecidableEq X] [Fintype X] :=
  GL X (Puiseux J K)

/-- Arithmetic gate through the cloud. -/
abbrev Fleet (J K : Type) [Field K] {ι : Type} (X : Reg ι) :=
  ∀ i, Air J K (X i)

namespace Puiseux.GrowthBudget

variable {J K X : Type} [Field K] [NumberField K] [Fintype J] [DecidableEq X] [Fintype X]
  {e : J → ℕ+}

/-- Raw coefficient budget, both ways. -/
def ProfileBounds (s : GrowthBudget K e) (A : Air J K X) : Prop :=
  s.Holds A.val ∧ s.Holds (A⁻¹).val

/-- Convolution-ready budget, both ways. -/
def Carries (s : GrowthBudget K e) (A : Air J K X) : Prop :=
  s.Full A.val ∧ s.Full (A⁻¹).val

variable {s : GrowthBudget K e} {A : Air J K X}

theorem ProfileBounds.swell (h : s.ProfileBounds A) : s.swell.Carries A :=
  ⟨h.1.swell, h.2.swell⟩

theorem Carries.funds (h : s.Carries A) : s.ProfileBounds A :=
  ⟨h.1.holds, h.2.holds⟩

theorem ProfileBounds.inv (h : s.ProfileBounds A) : s.ProfileBounds A⁻¹ := ⟨h.2, h.1⟩
theorem Carries.inv (h : s.Carries A) : s.Carries A⁻¹ := ⟨h.2, h.1⟩

end Puiseux.GrowthBudget

section
variable {X : Type} [DecidableEq X] [Fintype X]

/-- Permutation as an invertible matrix (convention of `Equiv.pmat`;
as in `OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Prism`, just `permMatrixHom` to units). -/
def glPerm (R : Type*) [CommRing R] : Equiv.Perm X →* GL X R :=
  permMatrixHom.toHomUnits

variable {R S : Type*} [CommRing R] [CommRing S]

@[simp] lemma glPerm_val (σ : X ≃ X) : (glPerm R σ).val = σ.pmat R := rfl
@[simp] lemma glPerm_inv_val (σ : X ≃ X) : ((glPerm R σ)⁻¹).val = σ.symm.pmat R := rfl

lemma map_glPerm (φ : R →+* S) (σ : X ≃ X) :
    GeneralLinearGroup.map φ (glPerm R σ) = glPerm S σ :=
  Units.ext (σ.pmat_map φ)

end

namespace Script

variable {ι : Type} {G H : Reg ι → Type*} {X : Reg ι}
  {R S : Type*} [CommRing R] [CommRing S]
  (i : ι)

/-- Instantiate a script with invertible matrices at one index.
Uses columns for inputs, so `seq first second` multiplies on
the left by the denoted matrix of `second`. -/
def denote (f : ∀ Y, G Y → GL (Y i) R) :
    {X : Reg ι} → Script G X → GL (X i) R
  | _, .leaf g => f _ g
  | _, .perm σ => glPerm R (σ i)
  | _, .seq a b => b.denote f * a.denote f
  | _, .tensor a b => Groups.glTens (a.denote f, b.denote f)
  | _, .reindex σ a => Groups.glReindex (σ i) (a.denote f)

lemma denote_ident (f : ∀ Y, G Y → GL (Y i) R) :
    (ident X).denote i f = 1 := map_one (glPerm R)

lemma denote_map (g : ∀ Y, G Y → H Y) (f : ∀ Y, H Y → GL (Y i) R)
    (s : Script G X) :
    (s.map g).denote i f = s.denote i (fun Y x => f Y (g Y x)) := by
  induction s <;> simp [denote, *]

lemma map_denote (φ : R →+* S) (f : ∀ Y, G Y → GL (Y i) R) (s : Script G X) :
    GeneralLinearGroup.map φ (s.denote i f) =
    s.denote i (fun Y x => GeneralLinearGroup.map φ (f Y x)) := by
  induction s with
  | leaf => rfl
  | perm => exact map_glPerm ..
  | seq _ _ f g => rw [denote, denote, map_mul, f, g]
  | tensor _ _ f g => rw [denote, denote, Groups.map_glTens, f, g]
  | reindex _ _ f => rw [denote, denote, Groups.map_glReindex, f]

lemma denote_congr {f g : ∀ Y, G Y → GL (Y i) R} {s : Script G X}
    (h : s.All fun Y a => f Y a = g Y a) :
    s.denote i f = s.denote i g := by
  induction s with
  | leaf => exact h
  | perm => rfl
  | seq _ _ a b | tensor _ _ a b => rw [denote, denote, a h.1, b h.2]
  | reindex _ _ a => rw [denote, denote, a h]

variable {J K : Type} [Field K] {Y : Reg ι}

/-- Script built from arithmetic gates gives a single arithmetic gate. -/
def fleet (s : Script (Fleet J K) X) : Fleet J K X :=
  fun j => s.denote j (fun _ a => a j)

@[simp] lemma fleet_leaf (a : Fleet J K X) : (leaf a).fleet = a := rfl

@[simp] lemma fleet_perm (σ : ∀ i, X i ≃ X i) :
    (perm (G := Fleet J K) σ).fleet i = glPerm _ (σ i) := rfl

@[simp] lemma fleet_ident : (ident (G := Fleet J K) X).fleet i = 1 := denote_ident i _

@[simp] lemma fleet_seq (a b : Script (Fleet J K) X) :
    (a.seq b).fleet i = b.fleet i * a.fleet i := rfl

@[simp] lemma fleet_tensor (a : Script (Fleet J K) X) (b : Script (Fleet J K) Y) :
    (a.tensor b).fleet i = Groups.glTens (a.fleet i, b.fleet i) := rfl

@[simp] lemma fleet_reindex (σ : ∀ i, X i ≃ Y i) (a : Script (Fleet J K) X) :
    (a.reindex σ).fleet i = Groups.glReindex (σ i) (a.fleet i) := rfl

end Script

/-- Storing scalar shifts at leaves (in raw temperature units). -/
abbrev ShearCalibration (α : Type*) := OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term α

end OAI.NumberTheory.Transcendence.VolumeComparison

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term

variable {α β γ : Type*}

/-- Predicate holds on all the leaves, including their shift tags. -/
@[simp] def All (P : α → ℝ → Prop) : Term α → Prop
  | .leaf a t => P a t
  | .sup u v | .inf u v => u.All P ∧ v.All P

@[simp] lemma all_map (P : β → ℝ → Prop) (g : α → β) (u : Term α) :
    (u.map g).All P ↔ u.All (fun a => P (g a)) := by
  induction u <;> simp [*]

@[simp] lemma all_bump (P : α → ℝ → Prop) (s : ℝ) (u : Term α) :
    (u.bump s).All P ↔ u.All (fun a t => P a (t + s)) := by
  induction u <;> simp [*]

variable {P Q : α → ℝ → Prop} {u : Term α}

lemma All.imp (h : u.All P) (k : ∀ a t, P a t → Q a t) : u.All Q := by
  induction u with
  | leaf => exact k _ _ h
  | sup _ _ x y | inf _ _ x y => exact ⟨x h.1, y h.2⟩

lemma all_and :
    u.All (fun a t => P a t ∧ Q a t) ↔ u.All P ∧ u.All Q := by
  induction u with
  | leaf => rfl
  | sup _ _ x y | inf _ _ x y =>
    rw [All, All, All, x, y]
    exact and_and_and_comm

lemma All.of_true (h : ∀ a t, P a t) : u.All P := by
  induction u <;> simp [*]

lemma all_iff {p : α → Prop} :
    u.All (fun a _ => p a) ↔ ∀ a ∈ u.support, p a := by
  induction u with
  | leaf => simp
  | sup _ _ x y | inf _ _ x y =>
    simp only [All, x, y, mem_support_sup, mem_support_inf, or_imp, forall_and]

lemma All.mem (h : u.All P) {a : α} (ha : a ∈ u.support) :
    ∃ t, P a t :=
  all_iff.mp (h.imp (Q := fun a _ => ∃ t, P a t) (fun _ t ht => ⟨t, ht⟩)) _ ha

open Filter in
lemma eventually_all {ι : Type*} {l : Filter ι} {R : ι → α → ℝ → Prop} :
    (∀ᶠ i in l, u.All (R i)) ↔ u.All (fun a t => ∀ᶠ i in l, R i a t) := by
  induction u <;> simp [eventually_and, *]

@[simp] lemma all_bi (P : γ → ℝ → Prop) (g : α → β → γ)
    (u : Term α) (v : Term β) :
    (u.bi g v).All P ↔ u.All (fun a t => v.All fun b s => P (g a b) (s + t)) := by
  induction u <;> simp [*]

@[simp] lemma size_bump (u : Term α) (s : ℝ) :
    (u.bump s).size = u.size := by
  induction u <;> simp [*]

@[simp] lemma size_bi (g : α → β → γ) (u : Term α) (v : Term β) :
    (u.bi g v).size = u.size * v.size := by
  induction u <;> simp [*, add_mul]

end OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term
