module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Mixed Hodge structures; compatibility with comparison systems

We work with rational mixed Hodge structures in coordinates. The rational vector space is
`n → ℚ` and its complexification is `n → ℂ` (column vectors). We specify the weight
filtration by complex subspaces defined over ℚ (equivalently, base-changed from ℚ; general
linear descent). For the abstract definition of opposition and Deligne pieces, see
`Groups.Hodge.OpposedDefs`.

We define the torus action via the Deligne splitting. Our sign convention is
`z₁^p z₂^q` on bidegree `(p,q)`; in particular `z₁⁻¹ z₂⁻¹` for Tate(1).
Using the negatives instead just precomposes the torus parameterization by inversion and
does not change the image. The Mumford–Tate group here is given by the smallest rational
algebraic subgroup containing this action. Its tensor characterization is separate.

`RSys.HasMHS` expresses compatibility: the operators in designated slots are the Hodge
torus, and the Hodge filtration in de Rham coordinates is defined over the coefficient
field. In particular, on the Betti side, this says that the data of a rational mixed Hodge
structure can be read off from the operators; in the API one need not keep the mixed Hodge
structure as separate data. Other conditions (e.g. that the weight filtration gives
subobjects) can be imposed separately.

This file gives definitions; see later files for theory (Deligne splitting, tensor
compatibility, strictness, etc.).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-- Complex points of the bigrading torus. -/
abbrev HT := ℂˣ × ℂˣ

/-- Standard character corresponding to a pair of indices. -/
def hodgeChar (i : ℤ × ℤ) : HT →* ℂ where
  toFun t := (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2
  map_one' := by simp
  map_mul' t s := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_zpow]
    exact mul_mul_mul_comm ..

lemma hodgeChar_apply (i : ℤ × ℤ) (t : HT) :
    hodgeChar i t = (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2 := rfl

lemma hodgeChar_add (i j : ℤ × ℤ) (t : HT) :
    hodgeChar (i + j) t = hodgeChar i t * hodgeChar j t := by
  simp only [hodgeChar_apply, Prod.fst_add, Prod.snd_add, zpow_add₀ (Units.ne_zero _)]
  exact mul_mul_mul_comm ..

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]

/-- Conjugation of a subspace. -/
def conjSub : Submodule ℂ V ≃o Submodule ℂ V :=
  (Submodule.orderIsoMapComap (starLinearEquiv ℂ)).symm

@[simp]
lemma mem_conjSub (S : Submodule ℂ V) (x : V) : x ∈ conjSub S ↔ star x ∈ S := Iff.rfl

@[simp]
lemma conjSub_conjSub (S : Submodule ℂ V) : conjSub (conjSub S) = S := by
  ext
  simp

lemma map_star_eq (S : Submodule ℂ V) :
    S.map (starLinearEquiv ℂ).toLinearMap = conjSub S := by
  change conjSub.symm S = _
  rw [OrderIso.symm_apply_eq, conjSub_conjSub]

end

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Rational mixed Hodge structure in coordinates. -/
@[ext]
structure MHS (n : Type) [DecidableEq n] [Fintype n] where
  /-- (Complexified) weight filtration. -/
  W : ℤ → Submodule ℂ (n → ℂ)
  /-- Hodge filtration. -/
  F : ℤ → Submodule ℂ (n → ℂ)
  /-- Weight filtration defined over ℚ. -/
  defined_W (w : ℤ) : DefinedOver ℚ (SetLike.coe (W w))
  /-- Three opposed filtrations. -/
  opposed : IsOpposed W F (fun q => conjSub (F q))

/-- Isomorphism of filtrations not required: a morphism just respects both. -/
structure MHS.IsHom (M : MHS n) (N : MHS m) (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  map_W (w : ℤ) : (M.W w).map f.mulVecLin ≤ N.W w
  map_F (p : ℤ) : (M.F p).map f.mulVecLin ≤ N.F p

/-- Sub mixed Hodge structure: a rational subspace such that the induced filtrations
are opposed. The induced weight filtration is then automatically defined over ℚ. -/
structure MHS.IsSub (M : MHS n) (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  opposed : IsOpposed (fun w => (M.W w).comap S.subtype)
    (fun p => (M.F p).comap S.subtype) (fun q => (conjSub (M.F q)).comap S.subtype)

/-- Hodge vector. -/
def MHS.IsHodge (M : MHS n) (v : n → ℂ) : Prop :=
  IsRationalPoint ℚ v ∧ v ∈ M.W 0 ∧ v ∈ M.F 0

/-! ## The Hodge torus and Mumford–Tate group -/

/-- Character space at bidegree `i`, for any family of invertible operators indexed by
the torus. -/
def hodgeSpace (T : HT → GL n ℂ) (i : ℤ × ℤ) : Submodule ℂ (n → ℂ) :=
  ⨅ t, Module.End.eigenspace (T t).val.mulVecLin (hodgeChar i t)

lemma mem_hodgeSpace {T : HT → GL n ℂ} {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ hodgeSpace T i ↔ ∀ t, (T t).val *ᵥ v = hodgeChar i t • v :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ => Module.End.mem_eigenspace_iff)

/-- Raw definition, convenient even before checking opposition: torus action on Deligne
pieces by the prescribed characters (if it exists). -/
def hodgeAction (W F : ℤ → Submodule ℂ (n → ℂ)) : HT →* GL n ℂ :=
  Classical.epsilon fun T => ∀ i,
    delignePiece W F (fun q => conjSub (F q)) i ≤ hodgeSpace T i

namespace MHS

variable (M : MHS n)

/-- Deligne splitting. -/
def piece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  delignePiece M.W M.F (fun q => conjSub (M.F q))

/-- Torus action on the Deligne splitting. -/
def action : HT →* GL n ℂ := hodgeAction M.W M.F

/-- Hodge cocharacter from the Deligne splitting, i.e. the first factor of the action. -/
def mu : ℂˣ →* GL n ℂ :=
  M.action.comp (MonoidHom.inl _ _)

lemma mu_apply (z : ℂˣ) : M.mu z = M.action (z,1) := rfl

/-- The Mumford–Tate group as rational algebraic subgroup closure. -/
def mt : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range M.action)

lemma action_mem_mt (t : HT) : M.action t ∈ M.mt :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self t)

lemma zClosed_mt : ZClosed (SetLike.coe M.mt) :=
  zClosed_zSubgroupClosureOver ..

lemma definedOver_mt : DefinedOver ℚ (SetLike.coe M.mt) :=
  definedOver_zSubgroupClosureOver ℚ _

lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (h : ∀ t, M.action t ∈ G) :
    M.mt ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ

/-- The system encoding a mixed Hodge structure by the action (the comparison part
is vacuous, as we work over the top field). -/
@[simps]
def sys : RSys ⊤ HT n where
  P := 1
  T := M.action

end MHS

/-! ## Systems and mixed Hodge structures -/

/-- Abbreviation for systems over qbar with operators indexed by the Hodge torus. We
don't include `IsMHS` in the type. -/
abbrev HSys (n : Type) [DecidableEq n] [Fintype n] :=
  RSys qbar HT n

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (h : HT → I)

/-- Compatibility of a system with a mixed Hodge structure: the torus action is part of
the data, and the Hodge filtration is defined over K on the de Rham side. -/
structure HasMHS (M : MHS n) : Prop where
  act (t : HT) : X.T (h t) = M.action t
  defined (p : ℤ) : DefinedOver K (SetLike.coe (X.dRSub (M.F p)))

/-- The system is compatible with a (necessarily unique) mixed Hodge structure. -/
def IsMHS : Prop := ∃ M, X.HasMHS h M

variable {X h} in
lemma HasMHS.isMHS {M : MHS n} (hM : X.HasMHS h M) : X.IsMHS h := ⟨M, hM⟩

/-- Bigrading read from the operators. -/
def hodgePiece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  hodgeSpace (fun t => X.T (h t))

/-- Weight filtration read from the operators. -/
def W (w : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : i.1 + i.2 ≤ w, X.hodgePiece h i

/-- Hodge filtration read from the operators. -/
def F (p : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : p ≤ i.1, X.hodgePiece h i

/-- Hodge filtration in de Rham coordinates. -/
def FdR (p : ℤ) : Submodule ℂ (n → ℂ) :=
  X.dRSub (X.F h p)

/-- Mumford–Tate group read from the operators (no mixed Hodge hypothesis needed
to make this definition). -/
def mt : Subgroup (GL n ℂ) :=
  (X.restrict ⊤ h).group

variable {X h}

lemma mem_hodgePiece {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ X.hodgePiece h i ↔ ∀ t, (X.T (h t)).val *ᵥ v = hodgeChar i t • v :=
  mem_hodgeSpace

variable (X h)

lemma hodgePiece_le_W (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.W h (i.1 + i.2) :=
  le_iSup₂_of_le i le_rfl le_rfl

lemma hodgePiece_le_F (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.F h i.1 :=
  le_iSup₂_of_le i le_rfl le_rfl

lemma mono_W : Monotone (X.W h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (le_trans hi hle) le_rfl

lemma anti_F : Antitone (X.F h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (hle.trans hi) le_rfl

lemma anti_FdR : Antitone (X.FdR h) :=
  fun _ _ hle => Submodule.map_mono (X.anti_F h hle)

lemma T_mem_mt (t : HT) : X.T (h t) ∈ X.mt h :=
  (X.restrict ⊤ h).T_mem_group t

lemma zClosed_mt : ZClosed (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).zClosed_group

lemma definedOver_mt : DefinedOver ℚ (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).definedOver_group

lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (ha : ∀ t, X.T (h t) ∈ G) :
    X.mt h ≤ G := by
  refine (X.restrict ⊤ h).group_le hG hQ ha (fun σ hσ => ?_)
  have : σ = .refl _ := RingEquiv.ext fun z => hσ ⟨z, trivial⟩
  rw [jump, this, twist_refl, inv_mul_cancel]
  exact G.one_mem

lemma mt_le_group : X.mt h ≤ X.group :=
  X.mt_minimal h X.zClosed_group X.definedOver_group (fun _ => X.T_mem_group _)

variable {X h}

lemma HasMHS.mt_eq {M : MHS n} (hM : X.HasMHS h M) :
    X.mt h = M.mt := by
  apply le_antisymm
  · apply X.mt_minimal h M.zClosed_mt M.definedOver_mt
    intro t
    rw [hM.act]
    exact M.action_mem_mt t
  · apply M.mt_minimal (X.zClosed_mt h) (X.definedOver_mt h)
    intro t
    rw [← hM.act]
    exact X.T_mem_mt h t

variable {Y : RSys K I m} {f : Matrix m n ℂ}

lemma IsHom.map_hodgePiece_le (hf : X.IsHom Y f) (h : HT → I) (i : ℤ × ℤ) :
    (X.hodgePiece h i).map f.mulVecLin ≤ Y.hodgePiece h i := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  refine mem_hodgePiece.mpr fun t => ?_
  change _ *ᵥ (f *ᵥ v) = _ • (f *ᵥ v)
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, mem_hodgePiece.mp hv, mulVec_smul]

lemma IsHom.map_W_le (hf : X.IsHom Y f) (h : HT → I) (w : ℤ) :
    (X.W h w).map f.mulVecLin ≤ Y.W h w := by
  simp only [W, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i

lemma IsHom.map_F_le (hf : X.IsHom Y f) (h : HT → I) (p : ℤ) :
    (X.F h p).map f.mulVecLin ≤ Y.F h p := by
  simp only [F, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i

end RSys

end OAI.NumberTheory.Transcendence.Groups
