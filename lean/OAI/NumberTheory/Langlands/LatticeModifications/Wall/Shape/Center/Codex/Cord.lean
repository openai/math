module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex
public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanAPI

/-!
# Codex cost table
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex

open _root_.CategoryTheory AG Space GD

variable {R : Roster} {S : Shape R} {c : S.Center}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
variable [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)]

variable (P : c.Codex) (B : S.Batan)

def cord (v : (S.Panel → ℝ) × ℝ) : RA P.Z :=
  RA.pull P.f (∑ j, S.signed v.1 j • B.X j) + v.2 • P.ray

lemma cord_add (x y) : P.cord B (x+y) = P.cord B x + P.cord B y := by
  simp [cord,add_smul,Finset.sum_add_distrib]
  exact add_add_add_comm ..

lemma cord_smul (s : ℝ) (x) : P.cord B (s • x) = s • P.cord B x := by
  simp [cord,smul_add,mul_smul,← Finset.smul_sum]

def area : RA P.Z →ₗ[ℝ] ℝ := (RA.area S.arenaOrient).comp (RA.integral P.op)

def form : StencilForm S.dim ((S.Panel → ℝ) × ℝ) where
  table ls := if ls.length = S.dim then P.area (ls.map (P.cord B)).prod else 0
  vanish h := ite_eq_right h
  perm h := by rw [h.length_eq,(h.map _).prod_eq]
  add x y ls := by simp [cord_add,add_mul]; split <;> simp
  smul s x ls := by simp [cord_smul]


lemma form_table {ls} (h : List.length ls = S.dim) :
    (P.form B).table ls = P.area (ls.map (P.cord B)).prod :=
  ite_eq_left h

def trimCord (v : (S.Panel → ℝ) × ℝ) : P.gd.lineR :=
  linePull P.port (B.trimPrice v.1) + v.2 • P.tip

lemma stain_trimCord (v) : P.gd.stain (P.trimCord B v) = RA.pull P.w (P.cord B v) := by
  rw [trimCord,map_add,map_smul,stain_pull,B.leavePrice,P.stain,
    ← RA.pull_comp,P.sq.w,cord,map_add,map_smul,RA.pull_comp]

lemma stain_list (ls) :
    (((ls : List _).map (P.trimCord B)).map P.gd.stain).prod =
      RA.pull P.w (ls.map (P.cord B)).prod := by
  simp [map_list_prod,List.map_map,Function.comp_def,stain_trimCord]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex
