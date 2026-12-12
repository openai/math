module

import OAI.NumberTheory.Transcendence.Shared.Matrix.RankMinor
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Strictness
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ScalarExactness

/-!
# Hodge flags over the base

Projectors for the Hodge filtration; information detected in Mark fibers.
Also strictness for all compatible maps. For the latter
we use Banding's pseudo-inverse tools and reduce to the
following principle for pairs of maps of free modules:
fiberwise exact → constant ranks + universally exact.
Uses/modifies the iterated period constructions, including the constant rank arguments.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix Groups FormalFlags
open GeometricPeriods (Tin)

-- Guard against defeq hazards.
set_option maxHeartbeats 25000

public section

namespace FilteredBounds

variable {m n : Type} [Fintype m] [Fintype n] {R : Type*} [CommRing R]

-- Adapted from the analytic transversality argument for iterated periods (port to keep core imports small).
theorem le_iff {P : Matrix n n R} (hp : IsIdempotentElem P) (Q : Matrix n m R) :
    Q.mulVecLin.range ≤ P.mulVecLin.range ↔ P * Q = Q := by
  constructor
  · intro h
    refine ext_iff_mulVec.mpr fun v => ?_
    obtain ⟨w, hw⟩ := h (show Q *ᵥ v ∈ Q.mulVecLin.range from ⟨v,rfl⟩)
    rw [← mulVec_mulVec, ← hw, mulVecLin_apply, mulVec_mulVec, hp.eq]
  · intro h
    rw [← h]
    exact mat_range_mul_le ..

variable {H : Hall} [Tin]

theorem le {P : Matrix n n H.A} (hp : IsIdempotentElem P)
    (Q : Matrix n m H.A)
    (he : ∀ s, (Q.map (H.eval s)).mulVecLin.range ≤ (P.map (H.eval s)).mulVecLin.range)
    (x : H.A →+* R) :
    (Q.map x).mulVecLin.range ≤ (P.map x).mulVecLin.range := by
  classical
  have h : P * Q = Q := Hall.eval_matrix_ext fun s => by
    rw [Matrix.map_mul]
    exact (le_iff (hp.map (H.eval s).mapMatrix) _).mp (he s)
  rw [le_iff (show IsIdempotentElem (P.map x) from hp.map x.mapMatrix),
    ← Matrix.map_mul, h]

end FilteredBounds

namespace Panel.Projector

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X : Panel p H n} {f g : Matrix n n H.A} {i j : ℤ}
variable {R : Type} [CommRing R]

lemma via (hf : X.Projector i f) (s : H.Mark) :
    (f.map (H.eval s)).mulVecLin.range.map (X.P s).val.mulVecLin = (X.fiber s).F i := by
  rw [hf.flag, mulVecLin_mul, LinearMap.range_comp]

variable [Tin]

lemma sub (hf : X.Projector i f) (hg : X.Projector j g) (h : i ≤ j) (x : H.A →+* R) :
    (g.map x).mulVecLin.range ≤ (f.map x).mulVecLin.range := by
  refine FilteredBounds.le hf.idem _ (fun s => ?_) x
  rw [hg.range, hf.range]
  exact X.anti_drape s h

lemma range_dFlag (hf : X.Projector i f) (x : H.A →+* R) :
    (f.map x).mulVecLin.range = X.dFlag x i :=
  let hg := Classical.epsilon_spec (show ∃ g, X.Projector i g from ⟨_,hf⟩)
  le_antisymm (hg.sub hf le_rfl x) (hf.sub hg le_rfl x)

omit [Tin] in
lemma finrank (hf : X.Projector i f) {k : Type} [Field k] (x : H.A →+* k) (s : H.Mark) :
    Module.finrank k (f.map x).mulVecLin.range = Module.finrank ℂ ((X.fiber s).F i) :=
  hf.rank x s

lemma full (hf : X.Projector i f) (s : H.Mark) (h : (X.fiber s).F i = ⊤) (x : H.A →+* R) :
    (f.map x).mulVecLin.range = ⊤ := by
  have a := FilteredBounds.le hf.idem (1 : Matrix n n H.A) (fun t => by
    rw [Submodule.eq_top_of_finrank_eq (S := (f.map (H.eval t)).mulVecLin.range)
      (by rw [hf.finrank _ s, h, finrank_top])]
    exact le_top) x
  apply top_unique
  simpa using a

lemma empty (hf : X.Projector i f) (s : H.Mark) (h : (X.fiber s).F i = ⊥) (x : H.A →+* R) :
    (f.map x).mulVecLin.range = ⊥ := by
  have a := FilteredBounds.le (IsIdempotentElem.zero : IsIdempotentElem (0 : Matrix n n H.A)) f
    (fun t => by
      rw [Submodule.finrank_eq_zero.mp ((hf.finrank (H.eval t) s).trans (by simp [h]))]
      exact bot_le) x
  apply bot_unique
  simpa using a

end Panel.Projector

theorem AlgebraicFlagLaws.of_prerequisites [Tin] : AlgebraicFlagLaws where
  gleam {p _ H n _ _ X} h := {
    projector := fun x _ _ hf => (hf.range_dFlag x).symm
    good := fun x => {
      anti := fun {i j} hij =>
        (Classical.epsilon_spec (h.alg i)).sub (Classical.epsilon_spec (h.alg j)) hij x
      top := by
        obtain ⟨i,a⟩ := (X.fiber H.zero).opposed.topF
        exact ⟨i,(Classical.epsilon_spec (h.alg i)).full _ a x⟩
      bot := by
        obtain ⟨i,a⟩ := (X.fiber H.zero).opposed.botF
        exact ⟨i,(Classical.epsilon_spec (h.alg i)).empty _ a x⟩
    }
    rank := fun x s i => (Classical.epsilon_spec (h.alg i)).finrank x s
    eval := fun s => funext fun i => (Classical.epsilon_spec (h.alg i)).via s
    pull := fun f _ _ x => funext fun i =>
      (((Classical.epsilon_spec (h.alg i)).pull f).range_dFlag x).symm
  }

end

namespace FilteredBounds

open Function

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {H : Hall}

def Clear (f : Matrix n m H.A) (g : Matrix p n H.A) : Prop :=
  ∀ s, Exact (f.map (H.eval s)).mulVec (g.map (H.eval s)).mulVec

namespace Clear

variable [Tin] {f : Matrix n m H.A} {g : Matrix p n H.A}

omit [Fintype p] [Fintype n] [Fintype m] in
lemma zero {M : Matrix n m H.A} (z : ∀ s, M.map (H.eval s) = 0) : M = 0 :=
  Hall.eval_matrix_ext fun s => (z s).trans (by simp)

local notation "η" => algebraMap H.A (FractionRing H.A)

lemma ranks (h : Clear f g) (s : H.Mark) :
    (f.map (H.eval s)).rank = (f.map η).rank ∧ (g.map (H.eval s)).rank = (g.map η).rank := by
  have z : g * f = 0 := zero fun t => by
    rw [Matrix.map_mul]
    exact mat_exact_mul (h t)
  have lo : (g.map (H.eval s)).rank + (f.map (H.eval s)).rank = Fintype.card n := by
    have := (g.map (H.eval s)).mulVecLin.finrank_range_add_finrank_ker
    rw [mat_exact_iff.mp (h s), Module.finrank_fintype_fun_eq_card] at this
    exact this
  have hi : (g.map η).rank + (f.map η).rank ≤ Fintype.card n :=
    rank_add_rank_le_card_of_mul_eq_zero (by rw [← Matrix.map_mul, z]; simp)
  have i := f.rank_map_le_of_injective η (H.eval s) (IsFractionRing.injective ..)
  have j := g.rank_map_le_of_injective η (H.eval s) (IsFractionRing.injective ..)
  omega

lemma rank (h : Clear f g) {k : Type} [Field k] (x : H.A →+* k) (s : H.Mark) :
    (f.map x).rank = (f.map (H.eval s)).rank :=
  (Polish.rank (fun t => (h.ranks t).1) x).trans (h.ranks s).1.symm

-- As in Banding's exact_after.
lemma exact (h : Clear f g) {R : Type} [CommRing R] (x : H.A →+* R) :
    Exact (f.map x).mulVec (g.map x).mulVec := by
  classical
  obtain ⟨F,hF⟩ := Polish.split fun t => (h.ranks t).1
  obtain ⟨G,hG⟩ := Polish.split fun t => (h.ranks t).2
  have z (t : H.Mark) := (exact_map_pseudo hF hG _).mp (h t)
  rw [exact_map_pseudo hF hG x, zero (fun t => (z t).1), zero (fun t => (z t).2)]
  simp

end Clear

omit [Fintype m] [Fintype p] in
lemma ker_fromRows {R : Type} [CommRing R] (A : Matrix m n R) (B : Matrix p n R) :
    (A.fromRows B).mulVecLin.ker = A.mulVecLin.ker ⊓ B.mulVecLin.ker := by
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply, fromRows_mulVec, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i), funext fun j => congrFun h (.inr j)⟩
  · rintro ⟨h,h'⟩
    rw [h,h']
    ext (_ | _) <;> rfl

end FilteredBounds

namespace Panel.Map

open FilteredBounds Function

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [Tin] [Clarity]
  {X : Panel p H m} {Y : Panel p H n} (f : X.Map Y) {i : ℤ}
  {P : Matrix m m H.A} {Q : Matrix n n H.A}

/-- Encode algebraic strictness by an exact pair of matrices. -/
theorem crisp_pair (hp : X.Projector i P) (hq : Y.Projector i Q) :
    ∃ g : Matrix (n ⊕ n) n H.A, Clear (f.dR * P) g ∧
      ∀ {R : Type} [CommRing R] (x : H.A →+* R),
        (g.map x).mulVecLin.ker = (f.dR.map x).mulVecLin.range ⊓ Y.dFlag x i := by
  obtain ⟨F,hF⟩ := f.rankFacts.splits
  let g := (1 - f.dR * F).fromRows (1 - Q * 1)
  have ker {R} [CommRing R] (x : H.A →+* R) :
      (g.map x).mulVecLin.ker =
        (f.dR.map x).mulVecLin.range ⊓ (Q.map x).mulVecLin.range := by
    have hQ : Q * 1 * Q = Q := by rw [Matrix.mul_one, hq.idem.eq]
    rw [fromRows_map, ker_fromRows, range_pseudo (pseudo_map hF x),
      range_pseudo (pseudo_map hQ x)]
    simp only [Matrix.map_sub x x.map_sub, Matrix.map_one x x.map_zero x.map_one, Matrix.map_mul]
  refine ⟨g, fun s => ?_, fun x => by rw [ker, hq.range_dFlag]⟩
  rw [mat_exact_iff, ker, Matrix.map_mul, mat_range_mul, hp.range, hq.range, f.strict]

lemma crisp_strict (hX : X.Sound) (hY : Y.Sound) {R : Type} [CommRing R] (x : H.A →+* R) (i : ℤ) :
    (X.dFlag x i).map (f.dR.map x).mulVecLin =
      (f.dR.map x).mulVecLin.range ⊓ Y.dFlag x i := by
  obtain ⟨_, hp⟩ := hX.alg i
  obtain ⟨_, hq⟩ := hY.alg i
  obtain ⟨g, hg, ker⟩ := f.crisp_pair hp hq
  rw [← ker, mat_exact_iff.mp (hg.exact x), Matrix.map_mul, mat_range_mul, hp.range_dFlag]

open Module

lemma crisp_rank (hX : X.Sound) (hY : Y.Sound) {k : Type} [Field k]
    (x : H.A →+* k) (s : H.Mark) (i : ℤ) :
    finrank k ((X.dFlag x i).map (f.dR.map x).mulVecLin) =
      finrank ℂ (((X.fiber s).F i).map (f.β.map (algebraMap ℚ ℂ)).mulVecLin) := by
  obtain ⟨P, hp⟩ := hX.alg i
  obtain ⟨_, hq⟩ := hY.alg i
  obtain ⟨g, hg, -⟩ := f.crisp_pair hp hq
  rw [← hp.range_dFlag, ← mat_range_mul, ← Matrix.map_mul, hp.flag,
    ← mat_range_mul, ← Matrix.mul_assoc, ← f.comm, Matrix.mul_assoc, ← Matrix.map_mul]
  exact (hg.rank x s).trans (rank_mul_eq_right_of_isUnit_det _ _
    ((isUnit_iff_isUnit_det _).mp (Y.P s).isUnit)).symm

-- Mono/epi as in Groups.Hodge.Strict.
theorem crisp (hX : X.Sound) (hY : Y.Sound) : f.Crisp where
  strict := f.crisp_strict hX hY
  rank := f.crisp_rank hX hY
  mono x hf := by
    funext i
    apply Submodule.map_injective_of_injective
      (f := (f.dR.map x).mulVecLin) (f.inj_after x hf)
    rw [f.crisp_strict hX hY]
    exact (Submodule.map_comap_eq ..).symm
  epi x hf := funext fun i => ((f.crisp_strict hX hY x i).trans (by
    rw [LinearMap.range_eq_top.mpr (f.surj_after x hf), top_inf_eq])).symm

end Panel.Map

public theorem ModelStrictness.of_prerequisites [Tin] [Clarity] : ModelStrictness where
  crisp := Panel.Map.crisp

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
