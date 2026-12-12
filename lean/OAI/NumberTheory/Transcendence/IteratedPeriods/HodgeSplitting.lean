module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedLineVariation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FilteredFrameFamily
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan

/-! # Hodge splitting bases

The columns of a splitting basis are simultaneous eigenvectors for the
Hodge torus action. The weight and degree labels identify the associated
Hodge and weight filtrations. Conjugation in this basis also detects when
an action is mixed Hodge and its coordinates are adapted to the weights.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups DirectSum

variable {n : Type} [DecidableEq n] [Fintype n] {hod : HT → GL n ℂ}

def IsConjugateBidegree (i : ℤ × ℤ) (j : ℤ × ℤ) : Prop :=
  j = i.swap ∨ (j.1 < i.2 ∧ j.2 < i.1)

theorem isMHS_of_conjugateBidegree (hex : Exhausts hod)
    (defW : ∀ w, DefinedOver ℚ (SetLike.coe (hodgeW hod w)))
    (flip : ∀ i, conjSub (hodgeSpace hod i) ≤ part (hodgeSpace hod) (IsConjugateBidegree i)) :
    (hodgeSystem hod).IsMHS id := by
  have split : BiSplits (hodgeW hod) (hodgeF hod) (hodgeSpace hod) :=
    ⟨hex.isInternal, finite_hodgeSpace _, fun _ => rfl, fun _ => rfl⟩
  have real w := (defW w).conjSub_eq
  have cj := split.map (f := (starLinearEquiv ℂ).toLinearMap)
    (starLinearEquiv ℂ).surjective (by
      rw [LinearMap.ker_eq_bot.mpr (starLinearEquiv ℂ).injective]
      exact .bot _)
  simp only [map_star_eq, real] at cj
  have po (w p q : ℤ) (e : p + q = w) : conjSub (hodgeSpace hod (p,q)) ≤
      hodgeSpace hod (q,p) ⊔ hodgeW hod (w-1) := by
    rw [split.eqW]
    apply (flip _).trans
    apply part_le
    rintro i (rfl|⟨hi,hj⟩)
    · exact le_sup_left
    · exact le_sup_of_le_right (le_part _ _ (by omega))
  have opp := split.opposed cj (.of_le (fun w p q e => by
    simpa only [conjSub_conjSub, map_sup, real] using conjSub.monotone (po w p q e)) po)
  let M : MHS n := ⟨_, _, defW, opp⟩
  have pie := M.piece_unique hex (fun i => le_inf (split.le_W i) (split.le_F i)) fun p q => by
    apply (flip _).trans
    apply part_le
    rintro i (rfl|h)
    · exact le_sup_left
    · exact le_sup_of_le_right (le_part _ _ h)
  refine ⟨M, fun t => Eq.symm (M.action_eq ?_), fun _ => definedOver_top _⟩
  rw [← pie]
  exact fun _ _ h => mem_hodgeSpace.mp h t

/-! ## Splitting bases -/

def hodgeBidegree (wt d : n → ℕ) (i : n) : ℤ × ℤ :=
  (-(d i : ℤ), -(wt i : ℤ) + (d i : ℤ))

/-- The basis splits the torus action with the given labels.
The columns are eigenvectors. -/
def IsHodgeSplitting (hod : HT → GL n ℂ) (wt d : n → ℕ) (f : GL n ℂ) : Prop :=
  ∀ i, f.val.col i ∈ hodgeSpace hod (hodgeBidegree wt d i)

namespace IsHodgeSplitting

variable {wt d : n → ℕ} {f : GL n ℂ}

theorem iff_action :
    IsHodgeSplitting hod wt d f ↔ ∀ t,
      (hod t).val * f.val = f.val * diagonal (fun i => hodgeChar (hodgeBidegree wt d i) t) := by
  simp only [IsHodgeSplitting, mem_hodgeSpace]
  constructor
  · intro h t
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (h j t) i
  · intro h i t
    funext j
    change ((hod t).val * f.val) j i = _
    rw [h, mul_diagonal, mul_comm]
    rfl

variable (s : IsHodgeSplitting hod wt d f)

include s

theorem action (t : HT) :
    (hod t).val * f.val = f.val * diagonal (fun i => hodgeChar (hodgeBidegree wt d i) t) :=
  iff_action.mp s t

theorem action_inv (t : HT) :
    (f⁻¹).val * (hod t).val =
      diagonal (fun i => hodgeChar (hodgeBidegree wt d i) t) * (f⁻¹).val := by
  apply (Units.isUnit f).mul_left_cancel
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    ← Matrix.mul_assoc, ← s.action, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma vanishes {j} {v : n → ℂ} (hv : v ∈ hodgeSpace hod j) {i}
    (h : hodgeBidegree wt d i ≠ j) :
    ((f⁻¹).val *ᵥ v) i = 0 := by
  by_contra ne
  apply h
  apply hodgeChar_injective
  ext t
  have e := congrArg (fun M => (M *ᵥ v) i) (s.action_inv t).symm
  rw [← mulVec_mulVec, mulVec_diagonal, ← mulVec_mulVec,
    mem_hodgeSpace.mp hv, mulVec_smul] at e
  exact mul_right_cancel₀ ne e

omit s in
lemma supported (P : n → Prop) {S : Submodule ℂ (n → ℂ)}
    (h : ∀ i, P i → f.val.col i ∈ S) (v : n → ℂ)
    (hv : ∀ i, ¬ P i → ((f⁻¹).val *ᵥ v) i = 0) : v ∈ S := by
  let w := (f⁻¹).val *ᵥ v
  rw [show v = ∑ i, w i • f.val.col i from calc
    v = f.val *ᵥ w := by unfold w; rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    _ = _ := by funext; simp [mulVec, dotProduct, mul_comm]]
  apply S.sum_mem
  intro i _
  by_cases hi : P i
  · exact S.smul_mem _ (h i hi)
  rw [show w i = 0 from hv i hi, zero_smul]
  exact S.zero_mem

theorem space_le (j) {S : Submodule ℂ (n → ℂ)}
    (h : ∀ i, hodgeBidegree wt d i = j → f.val.col i ∈ S) :
    hodgeSpace hod j ≤ S :=
  fun _ hv => supported _ h _ (fun _ => s.vanishes hv)

theorem mem_space (j) (v : n → ℂ) :
    v ∈ hodgeSpace hod j ↔ ∀ i, hodgeBidegree wt d i ≠ j → ((f⁻¹).val *ᵥ v) i = 0 :=
  ⟨fun hv _ => s.vanishes hv,
    supported (fun i => hodgeBidegree wt d i = j) (by rintro i rfl; exact s i) v⟩

theorem mem_part (P : ℤ × ℤ → Prop) (v : n → ℂ) :
    v ∈ part (hodgeSpace hod) P ↔ ∀ i, ¬ P (hodgeBidegree wt d i) → ((f⁻¹).val *ᵥ v) i = 0 := by
  constructor
  · intro hv i hi
    suffices part (hodgeSpace hod) P ≤
        LinearMap.ker (LinearMap.proj i ∘ₗ (f⁻¹).val.mulVecLin) from this hv
    exact part_le fun j hj _ hu => s.vanishes hu (fun e => hi (e.symm ▸ hj))
  · exact supported (fun i => P (hodgeBidegree wt d i)) (fun i h => le_part _ _ h (s i)) v

theorem exhausts : Exhausts hod := by
  apply top_unique
  exact fun v _ => supported (fun _ => True)
    (fun i _ => le_iSup (hodgeSpace hod) _ (s i)) v
    (fun _ h => (h trivial).elim)

theorem mem_F (p : ℤ) (v : n → ℂ) :
    v ∈ hodgeF hod p ↔ ∀ i, -(d i : ℤ) < p → ((f⁻¹).val *ᵥ v) i = 0 := by
  simpa only [not_le] using! s.mem_part (fun b => p ≤ b.1) v

theorem realizes : FrameRealizesFiltration ⟨d, f⟩ (hodgeF hod) := s.mem_F

theorem F_one : hodgeF hod 1 = ⊥ := by
  apply bot_unique
  intro v hv
  have e : (f⁻¹).val *ᵥ v = 0 := funext (fun i => (s.mem_F _ _).mp hv i (by omega))
  rw [← one_mulVec v, ← f.mul_inv, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _

theorem mem_W (w : ℤ) (v : n → ℂ) :
    v ∈ hodgeW hod w ↔ ∀ i, w < -(wt i : ℤ) → ((f⁻¹).val *ᵥ v) i = 0 := by
  have eq i : (hodgeBidegree wt d i).1 + (hodgeBidegree wt d i).2 = -(wt i : ℤ) := by
    simp only [hodgeBidegree]; omega
  simpa only [eq, not_le] using! s.mem_part (fun b => b.1 + b.2 ≤ w) v

theorem weight (a : IsWeightAdapted hod wt) (i j) (h : wt i < wt j) : f.val i j = 0 := by
  apply (a.mem_W (-(wt j : ℤ)) (f.val.col j)).mp _ i (by omega)
  have : hodgeSpace hod (hodgeBidegree wt d j) ≤ hodgeW hod (-(wt j : ℤ)) :=
    le_iSup₂_of_le (hodgeBidegree wt d j) (by simp only [hodgeBidegree]; omega) le_rfl
  exact this (s j)

theorem weight_inv (a : IsWeightAdapted hod wt) (i j) (h : wt i < wt j) : (f⁻¹).val i j = 0 := by
  have u : Pi.single j 1 ∈ hodgeW hod (-(wt j : ℤ)) :=
    (a.mem_W _ _).mpr (fun _ l => Pi.single_eq_of_ne (fun e => by subst_vars; omega) _)
  simpa using (s.mem_W _ _).mp u i (by omega)

section

variable {m : Type} [Fintype m] [DecidableEq m] {hod' : HT → GL m ℂ}
  {wt' d' : m → ℕ} {g : GL m ℂ}

omit s [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m] in
theorem hodgeBidegree_eq_iff (j : n) (i : m) :
    hodgeBidegree wt d j = hodgeBidegree wt' d' i ↔ d j = d' i ∧ wt j = wt' i := by
  rw [hodgeBidegree, hodgeBidegree, Prod.mk.injEq]
  omega

theorem map (s' : IsHodgeSplitting hod' wt' d' g) (M : Matrix m n ℂ)
    (comm : ∀ t, M * (hod t).val = (hod' t).val * M) (i j)
    (h : hodgeBidegree wt' d' i ≠ hodgeBidegree wt d j) :
    ((g⁻¹).val * M * f.val) i j = 0 := by
  have v : M *ᵥ f.val.col j ∈ hodgeSpace hod' (hodgeBidegree wt d j) := by
    refine mem_hodgeSpace.mpr fun t => ?_
    rw [mulVec_mulVec, ← comm, ← mulVec_mulVec, mem_hodgeSpace.mp (s j), mulVec_smul]
  change (((g⁻¹).val * M) *ᵥ f.val.col j) i = 0
  rw [← mulVec_mulVec]
  exact s'.vanishes v h

end

theorem wt_standard (h : ∀ i j, wt i < wt j → f.val i j = 0)
    (w : ℤ) (v : n → ℂ) :
    v ∈ hodgeW hod w ↔ ∀ i, w < -(wt i : ℤ) → v i = 0 := by
  have e x : f.val *ᵥ x ∈ hodgeW hod w ↔ ∀ i, w < -(wt i : ℤ) → x i = 0 := by
    rw [s.mem_W, mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [← e]
  have next x (hx : x ∈ hodgeW hod w) : f.val *ᵥ x ∈ hodgeW hod w := by
    rw [e]
    rw [s.mem_W] at hx
    rw [← one_mulVec x, ← f.mul_inv, ← mulVec_mulVec]
    intro i hi
    apply Finset.sum_eq_zero
    intro j _
    by_cases l : wt i < wt j
    · exact mul_eq_zero_of_left (h _ _ l) _
    · exact mul_eq_zero_of_right _ (hx j (by omega))
  refine ⟨next v, fun h' => ?_⟩
  have inj := mulVec_injective_iff_isUnit.mpr f.isUnit
  let r : Module.End ℂ (hodgeW hod w) := f.val.mulVecLin.restrict next
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective (f := r)
    (fun x y p => Subtype.ext (inj (congrArg Subtype.val p))) ⟨_,h'⟩
  exact inj (congrArg Subtype.val hz) ▸ z.property

/-- Conjugation matrix in the splitting frame. -/
def conjMat (f : GL n ℂ) :=
  (f⁻¹).val * f.val.map (starRingEnd ℂ)

theorem adapted
    (h : ∀ i j, wt i < wt j → f.val i j = 0)
    (c : ∀ i j, conjMat f i j ≠ 0 → IsConjugateBidegree (hodgeBidegree wt d j) (hodgeBidegree wt d i)) :
    IsWeightAdapted hod wt := by
  refine ⟨isMHS_of_conjugateBidegree s.exhausts ?_ ?_, s.wt_standard h, s.F_one⟩
  · intro w σ _ x hx
    rw [SetLike.mem_coe, s.wt_standard h] at hx ⊢
    intro i hi
    exact (congrArg σ (hx i hi)).trans (map_zero _)
  · intro b
    rw [← map_star_eq, Submodule.map_le_iff_le_comap]
    apply s.space_le
    rintro j rfl
    rw [Submodule.mem_comap, s.mem_part]
    intro i hi
    exact not_ne_iff.mp (mt (c i j) hi)

theorem isConjugateBidegree_of_conj_ne_zero (a : IsWeightAdapted hod wt) (i j) (h : conjMat f i j ≠ 0) :
    IsConjugateBidegree (hodgeBidegree wt d j) (hodgeBidegree wt d i) := by
  suffices inc : ∀ b, conjSub (hodgeSpace hod b) ≤ part (hodgeSpace hod) (IsConjugateBidegree b) by
    by_contra ne
    apply h
    exact (s.mem_part ..).mp (inc _ (show star (f.val.col j) ∈ conjSub (hodgeSpace hod _) by
      simpa using s j)) i ne
  have e : a.isMHS.mhs.piece = hodgeSpace hod := a.isMHS.mhs_piece
  rw [← e]
  rintro ⟨p,q⟩
  refine (MHS.conjSub_piece_le ..).trans (sup_le (le_part _ _ (.inl rfl)) ?_)
  exact part_mono _ fun _ => Or.inr

theorem conj_perm (a : IsWeightAdapted hod wt) :
    ∃ σ : Equiv.Perm n, ∀ i, hodgeBidegree wt d (σ i) = (hodgeBidegree wt d i).swap := by
  have u : IsUnit (conjMat f) :=
    (f⁻¹).isUnit.mul (f.isUnit.map (starRingEnd ℂ).mapMatrix)
  obtain ⟨σ,hσ⟩ := MumfordTate.Spec.perm_ne_zero u
  have hf i := s.isConjugateBidegree_of_conj_ne_zero a _ _ (hσ i)
  have le i : wt i ≤ wt (σ i) := by
    have := hf i
    simp only [IsConjugateBidegree, hodgeBidegree, Prod.swap_prod_mk, Prod.mk.injEq] at this
    omega
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => le i)).mp
    (Equiv.sum_comp σ wt).symm
  exact ⟨σ, fun i => (hf i).resolve_right (by
    have := eq i (Finset.mem_univ i)
    simp only [hodgeBidegree]; omega)⟩

theorem exists_perm (a : IsWeightAdapted hod wt) :
    ∃ σ : Equiv.Perm n, ∀ i, d i + d (σ i) = wt i := by
  obtain ⟨σ,h⟩ := s.conj_perm a
  exact ⟨σ, fun i => by
    have e : -(d (σ i) : ℤ) = -(wt i : ℤ) + (d i : ℤ) := congrArg Prod.fst (h i)
    omega⟩

theorem le_weight (a : IsWeightAdapted hod wt) (i) : d i ≤ wt i := by
  obtain ⟨σ,h⟩ := s.exists_perm a
  rw [← h]; omega

theorem sum_deg_eq (a : IsWeightAdapted hod wt) : 2 * ∑ i, d i = ∑ i, wt i := by
  obtain ⟨σ,h⟩ := s.exists_perm a
  calc
    _ = ∑ i, (d i + d (σ i)) := by rw [Finset.sum_add_distrib, Equiv.sum_comp σ d, two_mul]
    _ = _ := by simp_rw [h]

end IsHodgeSplitting
end OAI.NumberTheory.Transcendence.IteratedPeriods
