module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Dull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MatchFrob
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.KRoof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.ProjectAPI

/-! # Projecting by Frobenius -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG Space Filter

noncomputable section

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] (j : ℕ)
  {X Y : Node k}

private lemma sep {i : ℤ} (h : i ≠ j) : (p : ℚ)^j - p^i ≠ 0 := by
  have hp : (1:ℚ) < p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  rw [← zpow_natCast]
  exact sub_ne_zero.mpr ((zpow_right_strictMono₀ hp).injective.ne (Ne.symm h))

private def strain : List ℤ → X.K →ₗ[ℚ] X.K
  | [] => LinearMap.id
  | i::is => let T := strain is
             if i = j then T else ((p:ℚ)^j - p^i)⁻¹ • ((WK.frobG p).comp T - (p^i:ℚ) • T)

/-- A rational polynomial in Frobenius fixing degree j and killing specified other degrees. -/
def sift (s : Finset ℤ) : X.K →ₗ[ℚ] X.K := strain p j s.toList

lemma Map.kPull_sift (u : Map Y X) (x) (s) :
    u.kPull (sift p j (X:=X) s x) = sift p j (X:=Y) s (u.kPull x) := by
  unfold sift
  induction s.toList with
  | nil => rfl
  | cons i is ih =>
    simp only [strain]
    split
    · exact ih
    simp [Map.kPull_frob,ih]

lemma Match.sifted {ι : Type} [Finite ι] {H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd} {j} {x A}
    (m : X.Match H j x A) (s) : X.Match H j (sift p j (X:=X) s x) A := by
  unfold sift
  induction s.toList with
  | nil => exact m
  | cons i is ih =>
    simp only [strain]
    split
    · exact ih
    rename_i n
    rw [← inv_smul_smul₀ (sep p j n) A, sub_smul]
    exact ((ih.frob p).sub (ih.smul _)).smul _

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]

@[expose] def Sifting (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] :=
  ∀ (X : Node k) (i : ℤ) (x : X.K),
    EO.part i (EO.charge (WK.frobG p x)) = (p ^ i : ℚ) • EO.part i (EO.charge x)

namespace Sifting
variable {p} (fr : Sifting k p)
include fr

lemma fixed (x : X.K) (s) :
    EO.part j (EO.charge (sift p j (X:=X) s x)) = EO.part j (EO.charge x) := by
  unfold sift
  induction s.toList with
  | nil => rfl
  | cons i is ih =>
    simp only [strain]
    split
    · exact ih
    rename_i n
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      map_smul,map_sub,fr X, zpow_natCast]
    erw [← sub_smul,inv_smul_smul₀ (sep p j n),ih]

private lemma killed (x : X.K) (is : List ℤ) {a : ℤ} (aj : a ≠ j)
    (e : a ∈ is ∨ EO.part a (EO.charge x) = 0) :
    EO.part a (EO.charge (strain p j (X:=X) is x)) = 0 := by
  induction is with
  | nil => simpa [strain] using e
  | cons i is ih =>
    simp only [strain]
    split
    · rename_i b
      exact ih (e.imp_left fun h => by simpa [b,aj] using h)
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      map_smul,map_sub,fr X]
    by_cases g : a = i
    · rw [g,sub_self,smul_zero]
    have z := ih (e.imp_left fun h => by simpa [g] using h)
    rw [z,smul_zero,smul_zero,sub_self,smul_zero]

variable [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma finite (x : X.K) (h : EO.FiniteParts (EO.charge x)) :
    ∀ᶠ s in atTop, EO.charge (sift p j (X:=X) s x) = EO.part j (EO.charge x) := by
  obtain ⟨s,hs⟩ := h
  filter_upwards [eventually_ge_atTop s] with t e
  refine EO.part_ext X.closed (fun i => ?_)
  by_cases ni : i = (j : ℤ)
  · subst i; rw [(EO.part_degree X.closed _ _).part_self X.closed, fr.fixed]
  rw [(EO.part_degree X.closed _ _).part_zero X.closed ni]
  exact fr.killed _ _ _ ni (if hi : i ∈ s then .inl (by simpa using e hi) else .inr (hs i hi))

variable [EAPI k] [WK.StackAPI k] [ChargeAPI k]

lemma projects {u : Y.Map X} {h : u.Strict}
    (a : EO.Calibrates u.map h) (x : X.K) :
    ∀ᶠ s in atTop, u.pull (EO.charge (sift p j (X:=X) s x)) =
      u.pull (EO.part j (EO.charge x)) := by
  simp only [Map.pull_charge,Map.kPull_sift,Map.pull_part]
  apply fr.finite
  rw [← Map.pull_charge,h.pull_eq]
  exact a.finiteParts _

lemma kills {j : ℕ} {Z : Node k}
    {u : Y.Map X} {v : Z.Map Y} {h : u.Strict} {g : v.Strict}
    (a : EO.Calibrates u.map h) (b : EO.Calibrates v.map g)
    {x : X.K} (e : EO.part j (EO.charge x) = 0) :
    ∀ᶠ s in atTop, v.kPull (u.kPull (sift p j (X:=X) s x)) = 0 := by
  filter_upwards [fr.projects j a x] with s q
  exact b.kernel _ (by rw [← Map.pull_charge,q,e,map_zero])

end Sifting
end

section
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]
  [ChowBM k] [Biv (Space k)] [ChowCharge k] [EAPI k] [WK.StackAPI k]
  [BMLaws (Space k)] [CycleAPI k] [ChargeAPI k]
  [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma low_project_of
    (fr : Sifting k p)
    (j : ℕ) {X Y : Node k} {u : Y.Map X} {h : u.Strict}
    (a : EO.Calibrates u.map h) (x : X.K) :
    ∃ x' : X.K,
      EO.part j (EO.charge x') = EO.part j (EO.charge x) ∧
      u.pull (EO.charge x') = u.pull (EO.part j (EO.charge x)) ∧
      Conveys j x x' := by
  obtain ⟨s,q⟩ := (fr.projects j a x).exists
  exact ⟨_,fr.fixed _ _ _,q,fun _ w _ _ _ _ m => by rw [Map.kPull_sift]; exact m.sifted p _⟩

lemma project_of
    (fr : Sifting k p) :
    ProjectAPI k := by
  constructor
  · intro j X Y u h a α
    rw [← Map.pull_part,h.pull_eq]
    exact a.lift _
  intro j X Y Z u v h g a b x y α e d
  obtain ⟨x',_,q,m⟩ := low_project_of p fr j a x
  rw [e,Map.pull_part,← d, Map.pull_charge] at q
  have z : v.kPull (u.kPull x' - y) = 0 :=
    b.kernel _ (by rw [map_sub,q,sub_self])
  rw [map_sub,sub_eq_zero] at z
  rw [← z]
  intro W w _ _ H A k
  rw [← Map.kPull_trans, ← Map.kPull_trans]
  rw [← Map.kPull_trans, ← Map.kPull_trans] at k
  exact m _ k

end

lemma dulling (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k] [ProjectAPI k] :
    Dulling k := by
  constructor
  intro j X Y Z u v x h g a b e W w _ _ _ _ m
  simpa using
    ProjectAPI.project (u:=u) (v:=v) (α:=0) (j:=j) (x:=x) (y:=0)
      a b (by simpa) (by simp) w m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
