module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Cov
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.CoordsProof

/-!
# Passing transversality

Connection calculation for *Arithmetic estimates* L19558–61: horizontal maps and specialization.
Also constant-lift calculation L19830. See `Cov` re priors.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

open Module

variable {m n : Type}

section
variable {R : Type} [CommRing R] [Algebra ℚ R]

lemma ModuleFlag.Griff.map [Fintype m] {F : ModuleFlag R m} {d e}
    (h : F.Griff d) {M : Matrix n m R}
    (he : ∀ v, e (M *ᵥ v) = M *ᵥ d v) :
    (F.map M).Griff e := by
  rintro i _ ⟨v,hv,rfl⟩
  exact ⟨_, h i v hv, (he _).symm⟩

lemma ModuleFlag.Griff.comap [Fintype m] {G : ModuleFlag R n} {d e}
    (h : G.Griff e) {M : Matrix n m R}
    (he : ∀ v, e (M *ᵥ v) = M *ᵥ d v) :
    (G.comap M).Griff d := by
  intro i v hv
  rw [mem_comap, ← he]
  exact h i _ hv

lemma ModuleFlag.Griff.plus {F : ModuleFlag R m} {G : ModuleFlag R n} {d e}
    (h : F.Griff d) (g : G.Griff e) {f : End ℚ (m ⊕ n → R)}
    (h₁ : ∀ v, d (v ∘ Sum.inl) = f v ∘ Sum.inl)
    (h₂ : ∀ v, e (v ∘ Sum.inr) = f v ∘ Sum.inr) :
    (F.plus G).Griff f := by
  intro i v hv
  rw [mem_plus, ← h₁, ← h₂]
  exact ⟨h i _ hv.1, g i _ hv.2⟩

lemma ModuleFlag.Griff.word {ι : Type} {F : ModuleFlag R n} {f : ι → End ℚ (n → R)}
    (h : ∀ k, F.Griff (f k)) {i v} (hv : v ∈ F i) (w : List ι) :
    word f w v ∈ F (i - w.length) := by
  induction w with
  | nil => simpa using hv
  | cons k w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← sub_sub, word_cons]
    exact h k _ _ ih
end

variable {K : Type} [Field K]

open PowerSeries

lemma mapCastA_L (M : Matrix n m K) :
    (castA M).map (algebraMap _ _) = castL M := by
  ext i j : 1
  exact (IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩ _).symm

lemma mapCenter_castA (M : Matrix n m K) :
    (castA M).map constantCoeff = M := by
  ext i j
  exact constantCoeff_C _

variable [Fintype m]

lemma latticeCoord_castA (M : Matrix n m K) (v) :
    latticeCoord (castA M *ᵥ v) = castL M *ᵥ latticeCoord v := by
  rw [latticeCoord_mulVec, mapCastA_L]

lemma centerCoord_castA (M : Matrix n m K) (v) :
    centerCoord (castA M *ᵥ v) = M *ᵥ centerCoord v := by
  rw [centerCoord_mulVec, mapCenter_castA]

lemma centerCoord_smul (a : K⟦X⟧) (v : n → K⟦X⟧) :
    centerCoord (a • v) = constantCoeff a • centerCoord v := by
  funext; simp [centerCoord_apply]

variable [CharZero K]

lemma constantCoeff_baseA (D : Derivation ℚ K K) (a) :
    constantCoeff (baseA D a) = D (constantCoeff a) := by
  simpa using coeff_baseA D a 0

lemma dsA_C (x : K) : dsA (C x) = 0 :=
  derivative_C

section
variable (A : Coeff K m)

lemma covLattice (d v) :
    covL A d (latticeCoord v) = latticeCoord (covA A d v) := by
  cases d with
  | some D =>
    rw [covL, covA, ← mapCastA_L]
    exact cov_map _ (baseLaurent_coe D) _ _
  | none =>
    simpa only [Matrix.map_zero (algebraMap _ _) (map_zero _), covA, covL]
      using! cov_map (algebraMap _ _) dsLaurent_coe' (0 : Matrix m m _) v

lemma cov_scaled (D v) :
    covA A (some D) ((X : K⟦X⟧) • v) = (X : K⟦X⟧) • covA A (some D) v := by
  rw [covA, cov_smul, baseA_X, zero_smul, add_zero]

lemma covCenter (D v) :
    covK A D (centerCoord v) = centerCoord (covA A (some D) v) := by
  have ctr (x : m → K⟦X⟧) : centerCoord x = constantCoeff ∘ x :=
    funext (centerCoord_apply x)
  have h := cov_map constantCoeff (fun x => (constantCoeff_baseA D x).symm) (castA (A D)) v
  rw [mapCenter_castA, ← ctr, ← ctr] at h
  exact h

lemma covA_C (D v) :
    covA A (some D) (C ∘ v) = C ∘ covK A D v :=
  cov_map _ (baseA_C D) _ _

lemma covA_none_C (v) : covA A none (C ∘ v) = 0 := by
  rw [covA, cov_apply, zero_mulVec, add_zero]
  exact funext fun _ => dsA_C _

variable {A} {F : ModuleFlag K⸨X⸩ m}

lemma ModuleFlag.Griff.integral {d} (h : F.Griff (covL A d)) :
    F.integral.Griff (covA A d) := by
  intro i v hv
  rw [mem_integral, ← covLattice]
  exact h i _ hv

lemma ModuleFlag.Griff.sp {D} (h : F.Griff (covL A (some D))) :
    F.sp.Griff (covK A D) := by
  rintro i _ ⟨v,hv,rfl⟩
  rw [covCenter]
  exact ⟨_, h.integral i _ hv, rfl⟩
end

section

variable [Fintype n]

private lemma cov_mulVec_map {R S : Type} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S]
    {D : Derivation ℚ R R} {d : Derivation ℚ S S}
    {A : Matrix m m R} {B : Matrix n n R} {M : Matrix n m R}
    (f : R →+* S) (hf : ∀ x, d (f x) = f (D x))
    (h : B * M + M.map D = M * A) (v) :
    cov d (B.map f) (M.map f *ᵥ v) = M.map f *ᵥ cov d (A.map f) v := by
  apply cov_mulVec
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← h]
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, hf, map_add]

private lemma cov_zero_map {R S : Type} [CommRing R]
    [CommRing S] [Algebra ℚ S]
    {d : Derivation ℚ S S} (f : R →+* S) (hf : ∀ x, d (f x) = 0)
    (M : Matrix n m R) (v) :
    cov d 0 (M.map f *ᵥ v) = M.map f *ᵥ cov d 0 v := by
  apply cov_mulVec
  rw [Matrix.zero_mul, Matrix.mul_zero, zero_add]
  exact Matrix.ext fun _ _ => hf _

variable {A : Coeff K m} {B : Coeff K n} {M : Matrix n m K}

lemma Horizontal.covK_mulVec (h : Horizontal A B M) (D v) :
    covK B D (M *ᵥ v) = M *ᵥ covK A D v :=
  cov_mulVec (h D) v

lemma Horizontal.covA_mulVec (h : Horizontal A B M) (d v) :
    covA B d (castA M *ᵥ v) = castA M *ᵥ covA A d v := by
  cases d <;> simp only [covA, castA]
  · exact cov_zero_map (d := dsA) (algebraMap _ _) dsA_C M v
  · rename_i D
    exact cov_mulVec_map (algebraMap _ _) (baseA_algebraMap D) (h D) v

lemma Horizontal.covL_mulVec (h : Horizontal A B M) (d v) :
    covL B d (castL M *ᵥ v) = castL M *ᵥ covL A d v := by
  cases d <;> simp only [covL, castL]
  case none =>
    refine cov_zero_map (d := dsLaurent) (algebraMap _ _) (fun x => ?_) M v
    rw [IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩]
    change dsLaurent (↑(C x) : K⸨X⸩) = _
    rw [dsLaurent_coe', dsA_C]
    exact map_zero (algebraMap _ _)
  case some D =>
    refine cov_mulVec_map (d := baseLaurent D) (algebraMap _ _) (fun x => ?_) (h D) v
    simp only [IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩]
    change baseLaurent D (↑(C x) : K⸨X⸩) = _
    rw [baseLaurent_coe, baseA_C]
    rfl

end

namespace Coords

variable (B : Coords K) (A : Coeff K m)

lemma jets_le_step {F : ModuleFlag K m}
    (h : ∀ k, F.Griff (B.dir A k)) (hf : F.Good)
    {i v} (hv : v ∈ F i) (p : ℕ) :
    B.jets A p v ≤ F (i - p) := by
  rw [jets, Submodule.span_le]
  rintro _ ⟨w,hw,rfl⟩
  change w.length ≤ p at hw
  exact hf.anti (by omega) (ModuleFlag.Griff.word h hv w)

lemma word_dirA_C (v : m → K) (w) :
    word (B.dirA A) w (C ∘ v) = 0 ∨
      ∃ l, l.length = w.length ∧
        word (B.dirA A) w (C ∘ v) = C ∘ word (B.dir A) l v := by
  induction w with
  | nil => exact .inr ⟨[], rfl, rfl⟩
  | cons d w ih =>
    rw [word_cons, LinearMap.comp_apply]
    rcases ih with h | ⟨l,e,h⟩
    · left; rw [h, map_zero]
    · rw [h]
      cases d with
      | none => exact .inl (covA_none_C ..)
      | some k =>
        refine .inr ⟨k :: l, by simp [e], ?_⟩
        rw [word_cons, LinearMap.comp_apply]
        exact covA_C ..

lemma center_mem_jets {p T} (h : T ∈ B.orders A p) (v) :
    centerCoord (T (C ∘ v)) ∈ B.jets A p v := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,hw,rfl⟩ := h
    rcases B.word_dirA_C A v w with h|⟨l,e,h⟩
    · rw [h, map_zero]; exact Submodule.zero_mem _
    · rw [h, centerCoord_C]
      exact Submodule.subset_span ⟨l, show l.length ≤ p by rw [e]; exact hw, rfl⟩
  | zero => simp
  | add _ _ _ _ h g =>
    rw [LinearMap.add_apply, map_add]
    exact Submodule.add_mem _ h g
  | smul _ _ _ h =>
    rw [LinearMap.smul_apply, centerCoord_smul]
    exact Submodule.smul_mem _ _ h

end Coords

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
