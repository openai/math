module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Skiff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex.Cord
public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm.Tangential
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia

/-!
# The leading form reads moments on the orchard
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open MvPolynomial

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  {c : S.Center} {P : c.Codex} (J : Riding P)

section
variable (c) (B : S.Batan)

def wagon (w : S.Panel → ℝ) : RA c.orchard :=
  RA.pull c.bark (∑ j, S.signed (A := ℝ) w j • B.X j)

omit [TileOrientation R.p R.k R.n R.E] in
lemma wagon_kr (i) :
    c.wagon B (Regalia.kronecker i) = RA.pull c.bark (S.signed B.X i) := by
  classical
  rw [wagon, Finset.sum_eq_single i]
  · rcases i with ⟨a,i|i⟩ <;> simp [Regalia.kronecker]
  · rintro ⟨a,j|j⟩ - h <;> simp [Regalia.kronecker,h]
  · simp

def harvest : MvPolynomial S.Panel ℚ →ₗ[ℚ] ℝ :=
  ((RA.area c.orchardOrient).restrictScalars ℚ).comp
    (aeval (fun j => c.wagon B (Regalia.kronecker j))).toLinearMap

end

namespace Riding

include J

lemma area (x) : P.area x = RA.area c.orchardOrient (RA.integral J.op x) := by
  have := J.harbor.arena.rep.source
  have := J.harbor.orchard.rep.source
  rw [Codex.area,LinearMap.comp_apply,J.ride,
    RA.integral_thenAs _ _ J.harbor.proper J.proj.proper,
    RA.area_integral J.harbor.proper J.harbor.arena]
  rfl

omit [Good (pt R.k)] in
lemma ray_integral {i : ℕ} (hi : i ≤ c.a.dim) :
    RA.integral J.op (P.ray ^ i) = if i = c.a.dim then 1 else 0 := by
  rw [J.ray, ← map_pow, RA.integral_of, J.proj.integral_pow (Nat.lt_succ_of_le hi)]
  simp

variable (B : S.Batan)

lemma cord (w) :
    P.cord B w = RA.pull J.f (c.wagon B w.1) + w.2 • P.ray := by
  rw [Codex.cord,wagon,← RA.pull_comp,J.eq]

lemma low (ks : List _) {d : ℕ} (h : ks.length + d < c.a.dim) :
    RA.integral J.op (P.ray ^ d * (ks.map (P.cord B)).prod) = 0 := by
  induction ks generalizing d with
  | nil =>
    simp only [List.length_nil,zero_add] at h
    rw [List.map_nil,List.prod_nil,mul_one,J.ray_integral h.le,ite_eq_right h.ne]
  | cons w ks ih =>
    rw [List.length_cons] at h
    rw [List.map_cons,List.prod_cons,mul_left_comm,J.cord,add_mul,map_add,
      RA.integral_pull_mul _ J.proj.proper,
      ih (by omega),mul_zero,zero_add,smul_mul_assoc,← mul_assoc,← pow_succ',
      map_smul, ih (by omega), smul_zero]

lemma horizontal (ls : List _) ks
    (h : ls.length + List.length ks = S.dim) :
    (P.form B).table (ls.map (fun x => (x,0)) ++ ks) =
      RA.area c.orchardOrient ((ls.map (c.wagon B)).prod *
        RA.integral J.op (ks.map (P.cord B)).prod) := by
  rw [P.form_table B (by simpa), J.area,List.map_append,List.prod_append,List.map_map,
    ← RA.integral_pull_mul _ J.proj.proper,map_list_prod,List.map_map]
  simp [Function.comp_def,J.cord]

lemma tips : (P.form B).Tips c.tileDim := by
  intro ls lt ks
  by_cases h : ls.length + ks.length = S.dim
  · rw [J.horizontal _ _ _ h]
    have e := J.low B ks (d := 0) (by have := c.dim_split; omega)
    rw [pow_zero,one_mul] at e
    rw [e,mul_zero,map_zero]
  · exact (P.form B).vanish (by simpa)

lemma lead (ls : List S.Panel) (hl : ls.length = c.tileDim) :
    c.harvest B (ls.map X).prod = (P.form B).lead c.a.dim (ls.map Regalia.kronecker) := by
  have e : P.cord B (0,1) = P.ray := by simp [Codex.cord]
  rw [StencilForm.lead,J.horizontal _ _ _
    (by rw [List.length_map,List.length_replicate,hl,add_comm,← c.dim_split]),
    List.map_replicate,List.prod_replicate,e,J.ray_integral le_rfl,ite_eq_left rfl,mul_one]
  simp [harvest,map_list_prod,List.map_map,Function.comp_def]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Riding
