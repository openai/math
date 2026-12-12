module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.FlagRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Binary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
# Tensor rule and baseline comparison

*Arithmetic estimates*. Generalize from MizzleProof; now LawsProof uses this result.
Same work and
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

open Groups MatrixApprox
open scoped Kronecker

namespace FlagRules

variable {K : IntermediateField ℚ ℂ}
variable
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {X : Slot 2 K m} {Y : Slot 2 K n}
variable {b : FlagRules K}

def base (K : IntermediateField ℚ ℂ) (l : Bool) : FlagRules K :=
  ⟨Slot.IsSeed l⟩

def Fits (b : FlagRules K) (l : Bool) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F},
    b.seed X F → X.IsSeed l F

theorem baseFits (l : Bool) : (base K l).Fits l := fun h => h

section

variable [FlagMinimality] [IsAlgClosed K] {l : Bool}

lemma Grow.gen (w : b.Fits l) {F} (h : b.Grow X F) : X.GenL l F := by
  induction h with
  | seed f => exact (w f).genL
  | plus _ _ s f g => exact f.plus g s
  | comap _ a i g => exact g.comap a i
  | map _ a e f => exact f.map a e

lemma Settle.gen (w : b.Fits l) {F} (h : b.Settle X F) : X.GenK l F := by
  induction h with
  | sp f => exact (f.gen w).sp
  | plus _ _ s f g => exact f.plus g s
  | comap _ a i g => exact g.comap a i
  | map _ a e f => exact f.map a e

theorem growBase {F} (g : X.GenL l F) : (base K l).Grow X F :=
  (FlagMinimality.least K l).leastL _ {
    seed f := .seed f
    plus s f g := f.plus g s
    comap a i g := g.comap a i
    map a e f := f.map a e
  } g

end

def TensorClosed (b : FlagRules K) : Prop :=
  ∀ {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {X : Slot 2 K m} {Y : Slot 2 K n} {Z} {F G},
    b.seed X F → b.seed Y G → X.IsTensor Y Z → b.seed Z (F.tensor G)

def GoodFlags (b : FlagRules K) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F}, b.Grow X F → F.Good

section Combine
variable {p : Type} [DecidableEq p] [Fintype p] {Z : Slot 2 K p}
variable {F : ModuleFlag K⸨X⸩ m} {G : ModuleFlag K⸨X⸩ n} {H : ModuleFlag K⸨X⸩ p}

variable (b) in
def Combine (X : Slot 2 K m) (F : ModuleFlag K⸨X⸩ m)
    (Y : Slot 2 K n) (G : ModuleFlag K⸨X⸩ n) : Prop :=
  ∀ T, X.IsTensor Y T → b.Grow T (F.tensor G)

variable [Calendar] [MarkedBaseChange]

lemma Combine.symm (h : Combine b X F Y G) : Combine b Y G X F := by
  intro T t
  obtain ⟨S,s⟩ := X.exists_tensor Y
  have := (h S s).map (s.swap t) (mbij_basisMap _).2
  rwa [castL, basisMap_map, ModuleFlag.tensor_swap] at this

lemma Combine.plus (h : Combine b X F Z H) (g : Combine b Y G Z H)
    {W} (w : X.IsSum Y W) :
    Combine b W (F.plus G) Z H := by
  intro S s
  obtain ⟨T,t⟩ := X.exists_tensor Z
  obtain ⟨U,u⟩ := Y.exists_tensor Z
  obtain ⟨V,v⟩ := T.exists_sum U
  have := ((h T t).plus (g U u) v).map (w.distribute t u s v).2 (mbij_basisMap _).2
  rwa [castL, basisMap_map, ← ModuleFlag.tensor_plus, ← ModuleFlag.map_mul_mat, basisMap_symm_mul,
    ModuleFlag.map_one_mat] at this

lemma Combine.map (h : Combine b X F Z H)
    {M} (f : X.Map Y M) (epi : Function.Surjective M.mulVec) :
    Combine b Y (F.map (castL M)) Z H := by
  intro T t
  obtain ⟨S,s⟩ := X.exists_tensor Z
  have := (h S s).map (f.tensor (.id Z) s t) (msurj_kronecker epi msurj_one)
  rwa [castL, map_kron, Matrix.map_one _ (map_zero _) (map_one _),
    ModuleFlag.map_tensor, ModuleFlag.map_one_mat] at this

lemma Combine.comap (g : Combine b Y G Z H) (good : G.Good)
    {M} (f : X.Map Y M) (inj : Function.Injective M.mulVec) :
    Combine b X (G.comap (castL M)) Z H := by
  intro S s
  obtain ⟨T,t⟩ := Y.exists_tensor Z
  have := (g T t).comap (f.tensor (.id Z) s t) (minj_kronecker inj minj_one)
  rwa [castL, map_kron, Matrix.map_one _ (map_zero _) (map_one _),
    ModuleFlag.comap_tensor_left good H ((injective_mulVec_map_iff ..).mpr inj)] at this

variable (grows : b.GoodFlags)
include grows

lemma extend_tensor
    (seed : ∀ {d : Type} [DecidableEq d] [Fintype d] {U : Slot 2 K d} {E},
      b.seed U E → Combine b U E Y G)
    (h : b.Grow X F) :
    Combine b X F Y G := by
  induction h with
  | seed f => exact seed f
  | plus _ _ s f g => exact f.plus g s
  | comap t a i g => exact g.comap (grows t) a i
  | map _ a e f => exact f.map a e

theorem combines (tensor : b.TensorClosed)
    (f : b.Grow X F) (g : b.Grow Y G) : Combine b X F Y G := by
  refine extend_tensor grows (fun u => Combine.symm (extend_tensor grows ?_ g)) f
  exact fun v _ t => .seed (tensor v u t)

end Combine

variable [Calendar]

lemma HasGraph.grow {a : K⟦X⟧} (h : b.HasGraph a)
    {U : Slot 2 K Unit} (u : U.IsUnit) {V} (s : U.IsSum U V) :
    b.Grow V (ModuleFlag.graph a) := by
  obtain ⟨T,M,t,r,f⟩ := h
  have e : T.Map U 1 := by
    obtain ⟨D,i,j⟩ := exists_ge_ge T.D U.D
    refine ⟨D,i,j,?_⟩
    rw [t.on i, u.on j]
    exact ⟨.id _, by simp⟩
  have p : M.Map V 1 := by simpa using e.sum e r s
  have := f.map p (msurj_of_rightInverse (Matrix.one_mul 1))
  rwa [castL, Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat] at this

end FlagRules
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
