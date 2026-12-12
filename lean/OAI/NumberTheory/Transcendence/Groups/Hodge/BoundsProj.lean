module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Exhaust

/-!
# Strictness for bidegree regions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- Sum of coefficients on a set of characters. -/
lemma exists_region_functional (s : Set (ℤ × ℤ)) :
    ∃ l : (HT → ℂ) →ₗ[ℂ] ℂ, ∀ i, l (hodgeChar i) = s.indicator (1 : ℤ × ℤ → ℂ) i := by
  obtain ⟨l,hl⟩ := ((Finsupp.linearCombination ℂ (s.indicator (1 : ℤ × ℤ → ℂ))).comp
    linearIndependent_hodgeChar.repr).exists_extend
  refine ⟨l, fun i => ?_⟩
  have e := LinearMap.congr_fun hl ⟨_, Submodule.subset_span (Set.mem_range_self i)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    linearIndependent_hodgeChar.repr_eq_single i _ rfl] at e
  simpa using e

variable {T : HT → GL n ℂ} {S : HT → GL m ℂ} {s : Set (ℤ × ℤ)} {v : n → ℂ}

/-- Projector matrix on an arbitrary region of bidegrees.
Canonical on exhausted structures; natural even without exhaustion. -/
def hodgeProjector (T : HT → GL n ℂ) (s : Set (ℤ × ℤ)) : Matrix n n ℂ :=
  .of fun i j => (exists_region_functional s).choose fun t => (T t).val i j

lemma hodgeProjector_comm (s : Set (ℤ × ℤ)) {f : Matrix m n ℂ}
    (hf : ∀ t, f * (T t).val = (S t).val * f) :
    f * hodgeProjector T s = hodgeProjector S s * f := by
  ext i j
  simp only [mul_apply, hodgeProjector, of_apply]
  simp_rw [mul_comm _ (f _ j), ← smul_eq_mul, ← map_smul, ← map_sum]
  refine congrArg _ (funext fun t => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (f _ j) _]
  exact congrArg (fun x => x i j) (hf t)

lemma hodgeProjector_piece (s : Set (ℤ × ℤ)) {i} (hv : v ∈ hodgeSpace T i) :
    hodgeProjector T s *ᵥ v = (s.indicator (1 : ℤ × ℤ → ℂ) i) • v := by
  funext j
  rw [Pi.smul_apply, smul_eq_mul, ← (exists_region_functional s).choose_spec i]
  simp only [mulVec, dotProduct, hodgeProjector, of_apply]
  simp_rw [mul_comm _ (v _), ← smul_eq_mul, ← map_smul, ← map_sum]
  refine congrArg _ (funext fun t => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (v _) _]
  exact congrFun (mem_hodgeSpace.mp hv t) j

def hodgeRegion (T : HT → GL n ℂ) (s : Set (ℤ × ℤ)) : Submodule ℂ (n → ℂ) :=
  ⨆ i ∈ s, hodgeSpace T i

lemma hodgeRegion_singleton (T : HT → GL n ℂ) (i) : hodgeRegion T {i} = hodgeSpace T i := by
  simp [hodgeRegion]

lemma hodgeProjector_of_mem (hv : v ∈ hodgeRegion T s) :
    hodgeProjector T s *ᵥ v = v := by
  let p := LinearMap.ker ((hodgeProjector T s).mulVecLin - LinearMap.id)
  have le : hodgeRegion T s ≤ p := by
    refine iSup₂_le fun i hi x hx => sub_eq_zero.mpr ?_
    rw [mulVecLin_apply, hodgeProjector_piece s hx, Set.indicator_of_mem hi, Pi.one_apply,
      one_smul, LinearMap.id_apply]
  exact sub_eq_zero.mp (le hv)

lemma Exhausts.project_mem (h : Exhausts T) (s : Set (ℤ × ℤ)) (v : n → ℂ) :
    hodgeProjector T s *ᵥ v ∈ hodgeRegion T s := by
  refine h.induction v ?_ (fun _ _ ha hb => by rw [mulVec_add]; exact add_mem ha hb)
  intro i x hx
  rw [hodgeProjector_piece s hx]
  by_cases hi : i ∈ s
  · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (Submodule.smul_mem _ _ hx))
  · rw [Set.indicator_of_notMem hi, zero_smul]
    exact zero_mem _

lemma map_hodgeRegion_le {f : Matrix m n ℂ} (hf : ∀ t, f * (T t).val = (S t).val * f)
    (s : Set (ℤ × ℤ)) :
    (hodgeRegion T s).map f.mulVecLin ≤ hodgeRegion S s := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun i hi x hx => Submodule.mem_iSup_of_mem i
    (Submodule.mem_iSup_of_mem hi (mem_hodgeSpace.mpr fun t => ?_))
  change _ *ᵥ (f *ᵥ x) = _
  rw [mulVec_mulVec, ← hf t, ← mulVec_mulVec, mem_hodgeSpace.mp hx, mulVec_smul]
  rfl

lemma Exhausts.strict (h : Exhausts T) {f : Matrix m n ℂ}
    (hf : ∀ t, f * (T t).val = (S t).val * f)
    (s : Set (ℤ × ℤ)) :
    (hodgeRegion T s).map f.mulVecLin = hodgeRegion S s ⊓ LinearMap.range f.mulVecLin := by
  apply le_antisymm (le_inf (map_hodgeRegion_le hf s) (LinearMap.map_le_range ..))
  rintro _ ⟨hy, x, rfl⟩
  refine ⟨_, h.project_mem s x, ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec, hodgeProjector_comm s hf, ← mulVec_mulVec]
  exact hodgeProjector_of_mem hy

lemma hodgeRegion_mono (T : HT → GL n ℂ) : Monotone (hodgeRegion T) :=
  fun _ _ h => iSup₂_le fun i hi => le_iSup₂_of_le i (h hi) le_rfl

lemma hodgeRegion_univ (T : HT → GL n ℂ) :
    hodgeRegion T Set.univ = ⨆ i, hodgeSpace T i := by simp [hodgeRegion]

lemma hodgeRegion_empty (T : HT → GL n ℂ) :
    hodgeRegion T ∅ = ⊥ := by simp [hodgeRegion]

lemma hodgeRegion_union (T : HT → GL n ℂ) (s t) :
    hodgeRegion T (s ∪ t) = hodgeRegion T s ⊔ hodgeRegion T t := by
  refine le_antisymm (iSup₂_le fun i hi => ?_)
    (sup_le (hodgeRegion_mono T Set.subset_union_left)
      (hodgeRegion_mono T Set.subset_union_right))
  rcases hi with hi|hi
  · exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)

lemma map_hodgeProjector_le (T : HT → GL n ℂ) (s t) :
    (hodgeRegion T s).map (hodgeProjector T t).mulVecLin ≤ hodgeRegion T (s ∩ t) := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun i hi x hx => ?_
  rw [Submodule.mem_comap, mulVecLin_apply, hodgeProjector_piece t hx]
  by_cases ht : i ∈ t
  · exact Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem ⟨hi,ht⟩ (Submodule.smul_mem _ _ hx))
  · rw [Set.indicator_of_notMem ht, zero_smul]
    exact zero_mem _

lemma hodgeRegion_inter (T : HT → GL n ℂ) (s t) :
    hodgeRegion T (s ∩ t) = hodgeRegion T s ⊓ hodgeRegion T t :=
  le_antisymm (le_inf (hodgeRegion_mono T Set.inter_subset_left)
    (hodgeRegion_mono T Set.inter_subset_right))
    (fun x hx => map_hodgeProjector_le T s t ⟨x, hx.1, hodgeProjector_of_mem hx.2⟩)

lemma sum_hodgeProjector_of_mem {b : Finset (ℤ × ℤ)} (hv : v ∈ hodgeRegion T b) :
    (∑ i ∈ b, hodgeProjector T {i} *ᵥ v) = v := by
  unfold hodgeRegion at hv
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp_rw [mulVec_add, Finset.sum_add_distrib, ih₁, ih₂]
  | mem i x hx =>
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp_rw [mulVec_add, Finset.sum_add_distrib, ih₁, ih₂]
    | mem hi x hx =>
      change i ∈ b at hi
      simp [hodgeProjector_piece _ hx, Set.indicator, hi]

def hodgeSupport (T : HT → GL n ℂ) : Finset (ℤ × ℤ) :=
  (finite_hodgeSpace T).toFinset

lemma mem_hodgeSupport (T : HT → GL n ℂ) (i) :
    i ∈ hodgeSupport T ↔ hodgeSpace T i ≠ ⊥ := by simp [hodgeSupport]

lemma Exhausts.region_support (h : Exhausts T) : hodgeRegion T (hodgeSupport T) = ⊤ := by
  apply top_unique
  rw [← h]
  refine iSup_le fun i => ?_
  rcases eq_or_ne (hodgeSpace T i) ⊥ with e|e
  · rw [e]; exact bot_le
  · exact le_iSup₂_of_le i ((mem_hodgeSupport T i).mpr e) le_rfl

lemma Exhausts.sum_projector (h : Exhausts T) (v : n → ℂ) :
    (∑ i ∈ hodgeSupport T, hodgeProjector T {i} *ᵥ v) = v :=
  sum_hodgeProjector_of_mem (by rw [h.region_support]; trivial)

lemma Exhausts.of_injective (h : Exhausts S) {f : Matrix m n ℂ}
    (hf : ∀ t, f * (T t).val = (S t).val * f)
    (hi : Function.Injective f.mulVec) : Exhausts T := by
  refine top_unique fun v _ => ?_
  have e (i) : f *ᵥ (hodgeProjector T {i} *ᵥ v) = hodgeProjector S {i} *ᵥ (f *ᵥ v) := by
    rw [mulVec_mulVec, hodgeProjector_comm _ hf, mulVec_mulVec]
  have ev : (∑ i ∈ hodgeSupport S, hodgeProjector T {i} *ᵥ v) = v :=
    hi (by simp_rw [mulVec_sum, e]; exact h.sum_projector _)
  rw [← ev]
  refine Submodule.sum_mem _ fun i _ =>
    Submodule.mem_iSup_of_mem i (mem_hodgeSpace.mpr fun t => hi ?_)
  have hh := h.project_mem {i} (f *ᵥ v)
  rw [hodgeRegion_singleton] at hh
  rw [mulVec_smul, mulVec_mulVec, hf t, ← mulVec_mulVec, e,
    mem_hodgeSpace.mp hh t]

lemma Exhausts.of_surjective (h : Exhausts T) {f : Matrix m n ℂ}
    (hf : ∀ t, f * (T t).val = (S t).val * f)
    (hs : Function.Surjective f.mulVec) : Exhausts S := by
  rw [Exhausts, ← hodgeRegion_univ]
  apply top_unique
  have g : LinearMap.range f.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hs
  have e := map_hodgeRegion_le hf Set.univ
  rwa [hodgeRegion_univ T, h, Submodule.map_top, g] at e

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ}
variable {h : HT → I}

lemma Exhausts.of_mono (hy : Y.Exhausts h) (hf : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : X.Exhausts h :=
  hy.of_injective (fun _ => hf.comm _) hi

lemma Exhausts.of_epi (hx : X.Exhausts h) (hf : X.IsHom Y f)
    (hs : Function.Surjective f.mulVec) : Y.Exhausts h :=
  hx.of_surjective (fun _ => hf.comm _) hs

lemma Exhausts.subquotient (hy : Y.Exhausts h) (hs : X.Subquotient Y) : X.Exhausts h := by
  obtain ⟨_,_,_,_,hf,hi,hg,hs⟩ := hs
  exact (hy.of_mono hf hi).of_epi hg hs

lemma IsHom.strict_hodgePiece (hf : X.IsHom Y f) (hx : X.Exhausts h) (i) :
    (X.hodgePiece h i).map f.mulVecLin = Y.hodgePiece h i ⊓ LinearMap.range f.mulVecLin := by
  rw [hodgePiece, hodgePiece, ← hodgeRegion_singleton, ← hodgeRegion_singleton]
  exact hx.strict (fun _ => hf.comm _) _

lemma IsHom.strict_F (hf : X.IsHom Y f) (hx : X.Exhausts h) (p) :
    (X.F h p).map f.mulVecLin = Y.F h p ⊓ LinearMap.range f.mulVecLin :=
  hx.strict (S := fun t => Y.T (h t)) (fun _ => hf.comm _) {i | p ≤ i.1}

lemma IsHom.map_F_of_epi (hf : X.IsHom Y f) (hx : X.Exhausts h)
    (hs : Function.Surjective f.mulVec) (p) :
    (X.F h p).map f.mulVecLin = Y.F h p := by
  have hr : LinearMap.range f.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hs
  rw [hf.strict_F hx, hr, inf_top_eq]

lemma IsHom.comap_F_of_mono (hf : X.IsHom Y f) (hx : X.Exhausts h)
    (hi : Function.Injective f.mulVec) (p) :
    (Y.F h p).comap f.mulVecLin = X.F h p := by
  apply (Submodule.map_injective_of_injective (f := f.mulVecLin) hi)
  rw [hf.strict_F hx, Submodule.map_comap_eq, inf_comm]

lemma IsHom.strict_W (hf : X.IsHom Y f) (hx : X.Exhausts h) (p) :
    (X.W h p).map f.mulVecLin = Y.W h p ⊓ LinearMap.range f.mulVecLin :=
  hx.strict (S := fun t => Y.T (h t)) (fun _ => hf.comm _) {i | i.1 + i.2 ≤ p}

lemma IsHom.map_W_of_epi (hf : X.IsHom Y f) (hx : X.Exhausts h)
    (hs : Function.Surjective f.mulVec) (p) :
    (X.W h p).map f.mulVecLin = Y.W h p := by
  have hr : LinearMap.range f.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hs
  rw [hf.strict_W hx, hr, inf_top_eq]

lemma IsHom.comap_W_of_mono (hf : X.IsHom Y f) (hx : X.Exhausts h)
    (hi : Function.Injective f.mulVec) (p) :
    (Y.W h p).comap f.mulVecLin = X.W h p := by
  apply (Submodule.map_injective_of_injective (f := f.mulVecLin) hi)
  rw [hf.strict_W hx, Submodule.map_comap_eq, inf_comm]

lemma T_mulVec_mem_F (t : HT) {p} (hv : v ∈ X.F h p) :
    (X.T (h t)).val *ᵥ v ∈ X.F h p := by
  suffices X.F h p ≤ (X.F h p).comap (X.T (h t)).val.mulVecLin from this hv
  refine iSup₂_le fun i hi x hx => ?_
  rw [Submodule.mem_comap, mulVecLin_apply, mem_hodgePiece.mp hx t]
  exact (X.F h p).smul_mem _ (X.anti_F h hi (X.hodgePiece_le_F h i hx))

lemma mem_hodgePiece_zero_iff :
    v ∈ X.hodgePiece h 0 ↔ ∀ t, (X.T (h t)).val *ᵥ v = v := by
  simp [mem_hodgePiece, hodgeChar_apply]

end RSys
end OAI.NumberTheory.Transcendence.Groups
