module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.SubRule
public import OAI.NumberTheory.Langlands.KernelScalar

/-!
# Natural class maps for substitution rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open FundamentalCurve.Context _root_.CategoryTheory

variable {m n : ℕ}

section

variable {Z : Type} [Group Z]

def legs (i j : Fin n) : free Z n ⟶ free Z 2 := relabel ![i,j]

def rotate (r s : Z) : free Z 2 ⟶ free Z 2 :=
  toFree ![⟨(0 : Fin 2), r⟩, ⟨(1 : Fin 2), s⟩]

lemma legs_swap (i j : Fin n) : legs (Z := Z) j i ≫ legs 1 0 = legs i j := by
  apply hom_ext
  intro k
  change Fin 2 at k
  fin_cases k <;> simp [legs, relabel]

lemma legs_dd (i : Fin n) :
    (coord (free Z n) i).toOne ≫ dd = legs i i := by
  apply hom_ext
  intro k
  change Fin 2 at k
  fin_cases k <;> simp [dd, legs, relabel]

lemma sub_legs (s : free Z m ⟶ free Z n) (i j) :
    s ≫ legs i j = legs (s.label i).leg (s.label j).leg ≫
      rotate (s.label i).z (s.label j).z := by
  apply hom_ext
  intro k
  change Fin 2 at k
  fin_cases k <;> simp [legs, relabel, rotate]
  all_goals simp [Subst.pull, coord]

end

variable {K : Type} [Group K] [TopologicalSpace K] {H : Harmonic K}
    {D A : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup A] [Module ℂ A]
    (d : D →ₗ[ℂ] ℂ)
    (c : A →ₗ[ℂ] (H.R 2))

def cycle : Profiles D A n →ₗ[ℂ] (H.R n) :=
  Profiles.build (fun i => d.smulRight (H.e i)) (fun p =>
    (H.pullR (legs p.i p.j)).L.toLinearMap.comp c)

lemma cycle_vertex (i : Fin n) (x) :
    cycle d c (Profiles.vertex i x) = d x • H.e i := by
  rw [cycle, Profiles.build_vertex]; rfl

lemma cycle_edge (p : PairIdx n) (b) :
    cycle d c (Profiles.edge p b) = H.pullR (legs p.i p.j) (c b) := by
  rw [cycle, Profiles.build_edge]; rfl

variable (R : SubRule (TimeGroup K) D A)

structure CompatibleCycle : Prop where
  unary (r x) : d (R.unary r x) = TimeGroup.scale r * d x
  both (r s b) : c (R.both r s b) = H.pullR (rotate r s) (c b)
  swap (b) : c (R.swap b) = H.pullR (legs (1 : Fin 2) 0) (c b)
  collapse (b) : H.pullR dd (c b) = d (R.collapse b) • H.ornt

lemma pull_comp (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)
    (t : free (TimeGroup K) n ⟶ free (TimeGroup K) 2) (x) :
    H.pullR (s ≫ t) x = H.pullR s (H.pullR t x) := by rw [H.pullR_comp]; rfl

variable {d c R} (h : CompatibleCycle d c R)
include h

lemma CompatibleCycle.ordered (i j : Fin n) (b) :
    cycle d c (R.ordered i j b) = H.pullR (legs i j) (c b) := by
  rcases lt_trichotomy i j with e|rfl|e
  · rw [R.ordered_lt e, cycle_edge]
  · rw [R.ordered_self, cycle_vertex, ← legs_dd, pull_comp, h.collapse,
      map_smul, H.pullR_coord]
    rfl
  · rw [R.ordered_gt e, cycle_edge, h.swap, ← pull_comp, legs_swap]

theorem CompatibleCycle.natural (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)
    (f : Profiles D A n) :
    cycle d c (R.pull s f) = H.pullR s (cycle d c f) := by
  suffices (cycle d c).comp (R.pull s) =
      (H.pullR s).L.toLinearMap.comp (cycle d c) from DFunLike.congr_fun this f
  apply Profiles.ext_linear
  · intro i x
    change cycle d c (R.pull s _) = H.pullR s (cycle d c _)
    rw [R.pull_vertex, cycle_vertex, cycle_vertex, h.unary,
      map_smul, H.pullR_e, smul_smul, mul_comm]
  · intro p b
    change cycle d c (R.pull s _) = H.pullR s (cycle d c _)
    rw [R.pull_edge, h.ordered, cycle_edge, h.both, ← pull_comp, ← sub_legs, pull_comp]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
