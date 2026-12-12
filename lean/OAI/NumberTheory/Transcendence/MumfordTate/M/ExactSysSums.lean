module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSystemSpec
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Assembling sums of measured targets

Also retracts of systems, to help with the pure case.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open Deep Groups Matrix Function

local notation "s" => algebraMap ℚ ℂ

variable {pp : PP}
  {n m p : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq p] [Fintype p]
  {X : Sys ⊥ n} {Y : Sys ⊥ m} {Z : Sys ⊥ p}
  {l : Type} [DecidableEq l] [Fintype l]
  {a b : l → Type} [∀ i, DecidableEq (a i)] [∀ i, DecidableEq (b i)]
  [∀ i, Fintype (a i)] [∀ i, Fintype (b i)]
  {V : ∀ i, Sys ⊥ (a i)} {U : ∀ i, Sys ⊥ (b i)}

/-- Direct summand. -/
def SplitsOff (X : Sys ⊥ n) (Y : Sys ⊥ m) : Prop :=
  ∃ q j, Y.IsHom X q ∧ X.IsHom Y j ∧ q * j = 1

lemma splitsOff_iff :
    SplitsOff X Y ↔ ∃ q j, SplitMaps Y X q j := by
  constructor
  · rintro ⟨q,j,hq,hj,e⟩
    obtain ⟨q,rfl⟩ := isRationalPoint_matrix_iff_range.mp hq.rat
    obtain ⟨j,rfl⟩ := isRationalPoint_matrix_iff_range.mp hj.rat
    refine ⟨q,j,hq,hj,?_⟩
    apply Matrix.map_injective (s).injective
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one s (map_zero s) (map_one s), e]
  · rintro ⟨_,_,hq,hj,e⟩
    exact ⟨_,_,hq,hj,by rw [← Matrix.map_mul, e, Matrix.map_one s (map_zero s) (map_one s)]⟩

lemma SplitsOff.trans (h : SplitsOff X Y) (h' : SplitsOff Y Z) : SplitsOff X Z := by
  obtain ⟨q,j,hq,hj,e⟩ := h
  obtain ⟨r,u,hr,hu,d⟩ := h'
  exact ⟨_,_,hq.comp hr,hu.comp hj,by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc r, d, Matrix.one_mul, e]⟩

lemma SplitsOff.of_isomorphic (h : X.Isomorphic Y) : SplitsOff X Y := by
  obtain ⟨f,hf,hb⟩ := h
  obtain ⟨q,hq,e,_⟩ := hf.exists_inverse hb
  exact ⟨_,_,hq,hf,e⟩

lemma SplitsOff.twist (h : SplitsOff X Y) (t : ℤ) :
    SplitsOff (X.tateTwist tateSys t) (Y.tateTwist tateSys t) := by
  obtain ⟨_,_,hq,hj,e⟩ := h
  exact ⟨_,_,hq.tateTwist tateSys t,hj.tateTwist tateSys t,e⟩

lemma SplitsOff.iSum (h : ∀ i, SplitsOff (V i) (U i)) :
    SplitsOff (RSys.iSum V) (RSys.iSum U) := by
  choose q j hq hj e using h
  refine ⟨_,_,.iSum hq,.iSum hj,?_⟩
  rw [← blockDiagonal'_mul, funext e]
  exact blockDiagonal'_one

lemma twist_iSum (V : ∀ i, Sys ⊥ (a i)) (t : ℤ) :
    ((RSys.iSum V).tateTwist tateSys t).Isomorphic
      (RSys.iSum fun i => (V i).tateTwist tateSys t) := by
  refine ⟨1, RSys.isHom_to_iSum_iff.mpr (fun i => ?_), mbij_one⟩
  rw [Matrix.mul_one]
  exact (RSys.isHom_blockOut V i).tateTwist tateSys t

private lemma target_of_mono_impl {k : ℕ} {S : Fin k → Setup}
    {W : ∀ i, Sys ⊥ (S i).T} (h : ∀ i, (S i).Strong)
    (hr : ∀ i, (S i).Represents pp (W i))
    {q} (hq : X.IsHom (RSys.iSum W) q) (hi : Injective q.mulVec) :
    MeasurementTarget pp X := by
  obtain ⟨q,rfl⟩ := isRationalPoint_matrix_iff_range.mp hq.rat
  exact ⟨_,_,_,_,h,hr,hq,hi⟩

lemma target_mono (hy : MeasurementTarget pp Y)
    {q} (hq : X.IsHom Y q) (hi : Injective q.mulVec) : MeasurementTarget pp X := by
  obtain ⟨_,_,_,_,h,hr,hj,hj'⟩ := hy
  exact target_of_mono_impl h hr (hj.comp hq) (minj_mul hj' hi)

lemma target_represents {S : Setup} {W : Sys ⊥ S.T}
    (h : S.Strong) (hr : S.Represents pp W) : MeasurementTarget pp W :=
  target_of_mono_impl (S := fun _ : Fin 1 => S) (W := fun _ => W)
    (fun _ => h) (fun _ => hr) (RSys.isHom_blockIn (fun _ : Fin 1 => W) 0) (minj_blockIn ..)

omit [DecidableEq l] in
private lemma target_of_jointly {S : l → Setup}
    {W : ∀ i, Sys ⊥ (S i).T} (h : ∀ i, (S i).Strong)
    (hr : ∀ i, (S i).Represents pp (W i))
    {q : ∀ i, Matrix (S i).T n ℂ} (hq : ∀ i, X.IsHom (W i) (q i))
    (hi : ∀ x y, (∀ i, q i *ᵥ x = q i *ᵥ y) → x = y) :
    MeasurementTarget pp X := by
  let d := (Fintype.equivFin l).symm
  refine target_of_mono_impl (S := fun i => S (d i)) (W := fun i => W (d i))
    (fun i => h _) (fun i => hr _)
    (RSys.isHom_blockRows_iff.mpr (fun i => hq (d i))) ?_
  intro x y e
  refine hi x y fun i => ?_
  obtain ⟨j,rfl⟩ := d.surjective i
  simpa only [mulVec_mulVec,blockOut_blockRows] using
    congrArg (blockOut (fun j => (S (d j)).T) _ j).mulVec e

lemma target_iSum (h : ∀ i, MeasurementTarget pp (V i)) :
    MeasurementTarget pp (RSys.iSum V) := by
  choose k S W q hS hr hq hi using h
  refine target_of_jointly (S := fun i : Σ j, Fin (k j) => S i.1 i.2)
    (W := fun i => W i.1 i.2) (fun i => hS _ _) (fun i => hr _ _)
    (fun i => (RSys.isHom_blockOut _ i.2).comp ((hq i.1).comp (RSys.isHom_blockOut V i.1))) ?_
  intro x y he
  refine blockOut_ext_vec (fun i => hi i (blockOut_ext_vec (fun j => ?_)))
  simpa only [mulVec_mulVec] using he ⟨i,j⟩

lemma mixedGoal_subquotient (hg : GeometricAt pp ⊥ Y) (ht : MeasurementTarget pp Y)
    (hs : X.Subquotient Y) : MixedGoal pp X := by
  obtain ⟨m',V',_,q,hj,hi,hq,hs⟩ := hs
  obtain ⟨q,rfl⟩ := isRationalPoint_matrix_iff_range.mp hq.rat
  exact ⟨m',V',(sysRule pp ⊥).closed.subquotient hg (.of_mono hj hi),
    target_mono ht hj hi,q,hq,hs⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
