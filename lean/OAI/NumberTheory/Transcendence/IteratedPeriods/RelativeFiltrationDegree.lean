module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.OpposedFiltrationDegree

import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# IsRelativeFiltration monodromy and filtration degrees

The iterated graded spaces of an embedded subspace inherit Lefschetz
injections. The degree inequality is an equality precisely when the
inducedBifiltration filtration is compatible and these injections are surjective.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Filter Matrix OAI.NumberTheory.PadicHodge OAI.Algebra.DiscreteMoment Function

variable {n m : Type}

/-! ## Interval injections -/

abbrev Endo (n : Type) := (n → ℂ) →ₗ[ℂ] (n → ℂ)

/-- Injection between intervals (`B/A → D/C`). -/
structure GradedInjection (f : Endo n) (A B C D : CoordinateSubspace n) : Prop where
  ab : A ≤ B
  cd : C ≤ D
  map : B ≤ D.comap f
  iff (x) : x ∈ B → (f x ∈ C ↔ x ∈ A)

/-- Surjection condition (mod `C`). -/
def GradedSurjective (f : Endo n) (B C D : CoordinateSubspace n) : Prop :=
  ∀ y, y ∈ D → ∃ x ∈ B, f x - y ∈ C

lemma GradedInjection.sharp [Finite n] {f : Endo n} {A B C D : CoordinateSubspace n} (h : GradedInjection f A B C D) :
    SharpBound (hdim B - hdim A) (hdim D - hdim C) (GradedSurjective f B C D) := by
  let P := C.mkQ
  have ker : B ⊓ (C.mkQ ∘ₗ f).ker = A := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact le_antisymm (fun x hx => (h.iff x hx.1).mp hx.2)
      (fun x hx => ⟨h.ab hx, (h.iff x (h.ab hx)).mpr hx⟩)
  have b := (C.mkQ ∘ₗ f).finrank_map_add_finrank_inf_ker B
  have d := C.mkQ.finrank_map_add_finrank_inf_ker D
  rw [ker] at b
  rw [Submodule.ker_mkQ, inf_of_le_right h.cd] at d
  rw [hdim, ← b, hdim, hdim, ← d, hdim, Int.natCast_add, Int.natCast_add, add_sub_cancel_right,
    add_sub_cancel_right]
  have le : B.map (P ∘ₗ f) ≤ D.map P := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨f x, h.map hx, rfl⟩
  refine ⟨hdim_mono le, Int.ofNat_inj.trans ⟨?_,?_⟩⟩
  · intro rk y hy
    obtain ⟨x,hx,e⟩ := (Submodule.eq_of_le_of_finrank_eq le rk).ge
      (show P y ∈ D.map P from ⟨y,hy,rfl⟩)
    exact ⟨x,hx,(Submodule.Quotient.eq C).mp e⟩
  · intro onto
    apply le_antisymm (Submodule.finrank_mono le)
    apply Submodule.finrank_mono
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,e⟩ := onto y hy
    exact ⟨x,hx,(Submodule.Quotient.eq C).mpr e⟩

lemma GradedInjection.preimage {g : Endo m} {A B C D : CoordinateSubspace m} (h : GradedInjection g A B C D)
    {f : Endo n} {j : (n → ℂ) →ₗ[ℂ] (m → ℂ)} (comm : ∀ x, j (f x) = g (j x))
    {S : CoordinateSubspace n} (hs : S ≤ S.comap f) :
    GradedInjection f (S ⊓ A.comap j) (S ⊓ B.comap j) (S ⊓ C.comap j) (S ⊓ D.comap j) where
  ab := inf_le_inf le_rfl (Submodule.comap_mono h.ab)
  cd := inf_le_inf le_rfl (Submodule.comap_mono h.cd)
  map x hx := ⟨hs hx.1, show j (f x) ∈ D from (comm x).symm ▸ h.map hx.2⟩
  iff x hx := by
    simp only [Submodule.mem_inf, Submodule.mem_comap, comm]
    exact and_congr (iff_of_true (hs hx.1) hx.1) (h.iff (j x) hx.2)

/-! ## A grid -/

variable {W M : Fil n} {S : CoordinateSubspace n}

/-- The part of `M a` (on `S`) of filtrationDegree ≤ `j`, modulo `M (a-1)`.
Here we simply filter `S` by `W` before passing to associated graded
for `M`. -/
def inducedIntersection (W M : Fil n) (S : CoordinateSubspace n) (j a : ℤ) : CoordinateSubspace n :=
  (S ⊓ W j ⊓ M a) ⊔ (S ⊓ M (a-1))

/-- Condition on a 2D array `B`: Lefschetz injections. -/
def IsLefschetzInjective [DecidableEq n] [Fintype n] (N : Matrix n n ℂ) (B : ℤ → Fil n) : Prop :=
  ∀ (j : ℤ) (i : ℕ), GradedInjection (N^i).mulVecLin
    (B (j-1) (j+i)) (B j (j+i)) (B (j-1) (j-i)) (B j (j-i))

/-- Surjectivity companion to `IsLefschetzInjective`. -/
def IsLefschetzSurjective [DecidableEq n] [Fintype n] (N : Matrix n n ℂ) (B : ℤ → Fil n) : Prop :=
  ∀ (j : ℤ) (i : ℕ), GradedSurjective (N^i).mulVecLin (B j (j+i)) (B (j-1) (j-i)) (B j (j-i))

/-- `B`: an (exhaustive separated) filtration of the `M`-graded pieces
containing the inducedIntersection filtration. Monotonicity isn't required separately;
it's implied if one has `IsLefschetzInjective`. -/
structure Bifiltration (W M : Fil n) (S : CoordinateSubspace n) (B : ℤ → Fil n) : Prop where
  w : FiniteIncreasingFiltration W
  m : FiniteIncreasingFiltration M
  ge (j a : ℤ) : inducedIntersection W M S j a ≤ B j a
  le (j a : ℤ) : B j a ≤ S ⊓ M a
  low : ∀ᶠ j in atBot, ∀ a, B j a = S ⊓ M (a-1)

variable {B : ℤ → Fil n}

namespace Bifiltration

lemma high (h : Bifiltration W M S B) : ∀ᶠ j in atTop, ∀ a, B j a = S ⊓ M a := by
  filter_upwards [h.w.high] with j hj a
  refine le_antisymm (h.le j a) (le_trans ?_ (h.ge j a))
  rw [inducedIntersection, hj, inf_top_eq]
  exact le_sup_left

/-- Column masses at filtrationDegree ≤ `j`. -/
def rankDifference (M : Fil n) (S : CoordinateSubspace n) (B : ℤ → Fil n) (j a : ℤ) :=
  hdim (B j a) - hdim (S ⊓ M (a-1))

lemma fin (h : Bifiltration W M S B) (j : ℤ) : HasFiniteSupport (rankDifference M S B j) := by
  apply Profile.hasFiniteSupport
  constructor
  · filter_upwards [h.m.low] with a ha
    have : B j a = ⊥ := bot_unique ((h.le j a).trans (inf_le_right.trans ha.le))
    simp [rankDifference, this, bot_unique ((h.m.pred a).trans ha.le)]
  · obtain ⟨a,ha⟩ := h.m.top
    filter_upwards [eventually_gt_atTop a] with i hi
    rw [rankDifference, sub_eq_zero]
    apply congrArg hdim (le_antisymm _ (le_sup_right.trans (h.ge j i)))
    exact (h.le j i).trans (inf_le_inf le_rfl (le_top.trans
      (ha.ge.trans (h.m.mono (by omega)))))

lemma mass [Finite n] (h : Bifiltration W M S B) (j : ℤ) :
    SharpBound (hdim (S ⊓ W j)) (∑ᶠ a, rankDifference M S B j a) (∀ a, inducedIntersection W M S j a = B j a) := by
  have p := h.m.profile (S ⊓ W j)
  rw [← p.sum_difference]
  refine sharp_sum p.hasFiniteSupport_difference (h.fin j) ?_
  intro a
  have k := hdim_le_iff_eq_of_le (h.ge j a)
  have d : hdim (inducedIntersection W M S j a) + hdim (S ⊓ W j ⊓ M (a-1)) =
      hdim (S ⊓ W j ⊓ M a) + hdim (S ⊓ M (a-1)) := by
    simpa only [inducedIntersection, inf_inf_inf_comm (S ⊓ W j) (M a) S,
      inf_of_le_left (show S ⊓ W j ≤ S from inf_le_left), inf_of_le_right (h.m.pred a)] using
      hdim_modular (S ⊓ W j ⊓ M a) (S ⊓ M (a-1))
  simp only [rankDifference, difference]
  exact ⟨by have := k.le; omega, Iff.trans (by omega) k.eq_iff⟩

lemma step (M : Fil n) (S : CoordinateSubspace n) (B : ℤ → Fil n) (j a : ℤ) :
    rankDifference M S B j a - rankDifference M S B (j-1) a = hdim (B j a) - hdim (B (j-1) a) := by
  unfold rankDifference
  omega

lemma degree_bound [DecidableEq n] [Fintype n] {N : Matrix n n ℂ}
    (h : Bifiltration W M S B) (lef : IsLefschetzInjective N B) :
    filtrationDegree M S ≤ filtrationDegree W S ∧
    (filtrationDegree M S = filtrationDegree W S → IsLefschetzSurjective N B ∧ inducedIntersection W M S = B) := by
  have low : ∀ᶠ j in atBot, rankDifference M S B j = fun _ => 0 :=
    h.low.mono fun j hj => funext fun a => by rw [rankDifference, hj, sub_self]
  have hi : ∀ᶠ j in atTop, rankDifference M S B j = difference (fun a => hdim (S ⊓ M a)) :=
    h.high.mono fun j hj => funext fun a => by rw [rankDifference, hj]; rfl
  have h' := degree_grid (h.w.profile S) (h.m.profile S) _ h.fin low hi (fun j => (h.mass j).le)
  simp only [step] at h'
  specialize h' (by
    intro j a ha
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, a = j + i := ⟨(a-j).toNat, by omega⟩
    rw [show 2*j - (j+i) = j-i by omega]
    exact (lef j i).sharp.le)
  refine ⟨h'.le, fun eq => ?_⟩
  obtain ⟨sym,masses⟩ := h'.eq_iff.mp eq
  constructor
  · intro j i
    apply (lef j i).sharp.eq_iff.mp
    rw [sym, show 2*j - (j+i) = j-i by omega]
  · exact funext fun j => funext ((h.mass j).eq_iff.mp (masses j))

end Bifiltration

/-! ## Bands and the relative property -/

def weightIntersection (W M : Fil n) (j a : ℤ) : CoordinateSubspace n :=
  W j ⊓ M a ⊔ M (a-1)

lemma naive_top (W M : Fil n) : inducedIntersection W M ⊤ = weightIntersection W M := by
  funext j a
  simp [inducedIntersection, weightIntersection]

lemma band_le (m : FiniteIncreasingFiltration M) (W : Fil n) (j a : ℤ) :
    weightIntersection W M j a ≤ M a :=
  sup_le inf_le_right (m.pred a)

lemma band_pred (w : FiniteIncreasingFiltration W) (M : Fil n) (j a : ℤ) :
    weightIntersection W M (j-1) a ≤ weightIntersection W M j a :=
  sup_le_sup (inf_le_inf (w.pred j) le_rfl) le_rfl

lemma lower_band (w : FiniteIncreasingFiltration W) (M : Fil n) (j a : ℤ) :
    iteratedGradedDenominator W M j a = W j ⊓ weightIntersection W M (j-1) a := by
  rw [inf_comm, iteratedGradedDenominator, weightIntersection, sup_inf_assoc_of_le _ (inf_le_left.trans (w.pred j)),
    inf_comm (W j)]

variable [DecidableEq n] [Fintype n] {N : Matrix n n ℂ}

lemma band_lef (w : FiniteIncreasingFiltration W) (h : IsWeakRelativeFiltration N W M) :
    IsLefschetzInjective N (weightIntersection W M) := by
  intro j i
  have prev {v} (hv : v ∈ M (j+i-1)) : N^i *ᵥ v ∈ M (j-i-1) := by
    rw [show j-i-1 = j+i-1-2*i by omega]
    exact h.pow_M i hv
  have maps (k : ℤ) {x} (hx : x ∈ weightIntersection W M k (j+i)) : N^i *ᵥ x ∈ weightIntersection W M k (j-i) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [mulVec_add]
    refine Submodule.add_mem_sup ⟨h.pow_W i hu.1, ?_⟩ (prev hv)
    rw [show j-i = j+i-2*i by omega]
    exact h.pow_M i hu.2
  refine ⟨band_pred w .., band_pred w .., fun _ hx => maps _ hx,
    fun x hx => ⟨?_, maps _⟩⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [mulVecLin_apply, mulVec_add]
  intro hy
  have uy : N^i *ᵥ u ∈ iteratedGradedDenominator W M j (j-i) := by
    rw [lower_band w]
    refine ⟨h.pow_W i hu.1, ?_⟩
    exact (Submodule.add_mem_iff_left _ (Submodule.mem_sup_right (prev hv))).mp hy
  have ux := h.inj j i u hu uy
  rw [lower_band w] at ux
  exact Submodule.add_mem _ ux.2 (Submodule.mem_sup_right hv)

lemma relative_of_band (w : FiniteIncreasingFiltration W) (lef : IsLefschetzInjective N (weightIntersection W M))
    (onto : IsLefschetzSurjective N (weightIntersection W M))
    (hw : ∀ j, (W j).map N.mulVecLin ≤ W j)
    (hm : ∀ a, (M a).map N.mulVecLin ≤ M (a-2)) :
    IsRelativeFiltration N W M := by
  have weak : IsWeakRelativeFiltration N W M := by
    refine ⟨hw, hm, ?_⟩
    intro j i x hx hy
    rw [lower_band w] at hy ⊢
    exact ⟨hx.1, ((lef j i).iff x (Submodule.mem_sup_left hx)).mp hy.2⟩
  refine ⟨weak, ?_⟩
  intro j i y hy
  obtain ⟨x,hx,hxy⟩ := onto j i y (Submodule.mem_sup_left hy)
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨u,hu,?_⟩
  rw [lower_band w]
  refine ⟨Submodule.sub_mem _ (weak.pow_W i hu.1) hy.1, ?_⟩
  rw [mulVecLin_apply, mulVec_add, add_sub_right_comm] at hxy
  refine (Submodule.add_mem_iff_left _ ?_).mp hxy
  exact ((lef j i).iff v (Submodule.mem_sup_right hv)).mpr (Submodule.mem_sup_right hv)

/-! ## Ambient weak relative filtration -/

variable [DecidableEq m] [Fintype m] {J : Matrix m n ℂ} {N' : Matrix m m ℂ} {W' M' : Fil m}

/-- Embedding into data carrying a weak relative filtration. -/
structure RelativeFiltrationEmbedding (N : Matrix n n ℂ) (W : Fil n) (J : Matrix m n ℂ) (N' : Matrix m m ℂ)
    (W' M' : Fil m) : Prop where
  w : FiniteIncreasingFiltration W
  mapW (j : ℤ) : (W j).map N.mulVecLin ≤ W j
  inj : Injective J.mulVec
  respect (j : ℤ) : (W j).map J.mulVecLin ≤ W' j
  comm : J * N = N' * J
  w' : FiniteIncreasingFiltration W'
  m' : FiniteIncreasingFiltration M'
  weak : IsWeakRelativeFiltration N' W' M'

/-- Filtration inducedBifiltration by the ambient one on the `M`-graded pieces. -/
def inducedBifiltration (J : Matrix m n ℂ) (W' M' : Fil m) (S : CoordinateSubspace n) (j a : ℤ) :=
  S ⊓ (weightIntersection W' M' j a).comap J.mulVecLin

namespace RelativeFiltrationEmbedding

variable (h : RelativeFiltrationEmbedding N W J N' W' M')
include h

omit [DecidableEq n] in
lemma grid (S : CoordinateSubspace n) : Bifiltration W (pullbackFiltration J M') S (inducedBifiltration J W' M' S) where
  w := h.w
  m := h.m'.comap h.inj
  ge j a := by
    refine sup_le (fun x hx => ⟨hx.1.1, ?_⟩) (fun x hx => ⟨hx.1, ?_⟩)
    · exact Submodule.mem_sup_left ⟨h.respect j ⟨x,hx.1.2,rfl⟩, hx.2⟩
    · exact Submodule.mem_sup_right hx.2
  le j a := inf_le_inf le_rfl (Submodule.comap_mono (band_le h.m' W' j a))
  low := h.w'.low.mono fun j e a => by simp [inducedBifiltration, weightIntersection, e, pullbackFiltration]

lemma lef (hs : S.map N.mulVecLin ≤ S) : IsLefschetzInjective N (inducedBifiltration J W' M' S) := by
  intro j i
  refine (band_lef h.w' h.weak j i).preimage (j := J.mulVecLin) ?_ ?_
  · have comm : J * N^i = N'^i * J := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
          h.comm, Matrix.mul_assoc]
    simp only [mulVecLin_apply, mulVec_mulVec, comm, implies_true]
  · induction i with
    | zero =>
      intro x hx
      simpa using hx
    | succ i ih =>
      intro x hx
      rw [Submodule.mem_comap, mulVecLin_apply, pow_succ', ← mulVec_mulVec]
      exact hs ⟨_,ih hx,rfl⟩

omit [DecidableEq n] in
lemma degree_le (hs : S.map N.mulVecLin ≤ S) :
    filtrationDegree (pullbackFiltration J M') S ≤ filtrationDegree W S := by
  classical
  exact ((h.grid S).degree_bound (h.lef hs)).1

lemma relative (eq : filtrationDegree (pullbackFiltration J M') ⊤ = filtrationDegree W ⊤) :
    IsRelativeFiltration N W (pullbackFiltration J M') := by
  have l := h.lef (S := ⊤) le_top
  obtain ⟨onto, same⟩ := ((h.grid ⊤).degree_bound l).2 eq
  rw [← same, naive_top] at l onto
  refine relative_of_band h.w l onto h.mapW ?_
  rintro a _ ⟨x,hx,rfl⟩
  change J *ᵥ N *ᵥ x ∈ M' (a-2)
  rw [mulVec_mulVec, h.comm, ← mulVec_mulVec]
  exact h.weak.map_M a ⟨_,hx,rfl⟩

end RelativeFiltrationEmbedding

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
