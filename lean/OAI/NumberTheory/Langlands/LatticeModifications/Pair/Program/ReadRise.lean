module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.ProgramLength
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.AfterChain
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.SbDist
import Mathlib.Tactic.Linarith

/-!
# One-sided control of variation

Elementary; doesn't require any validity of the programs.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
  {X Y a b : S} (p : Program X) (q : Program Y)
local notation "l" => len S

lemma lip (one : l p.bat = 1) (U V : Sb (X ⊗ₒ a)) :
    (l).sbDist (p.after U) (p.after V) ≤ (l).sbDist U V := by
  have s : (tLeft p.bat).Scales 1 :=
    ⟨tLeft_exact _,fun Z => (len_tObj ..).trans (by rw [one]),zero_le_one⟩
  exact ((l).sbDist_sup_left ..).trans (((l).sbDist_pull ..).trans_eq (s.sbDist_eq U V))

lemma second_pull (f : Mor a b) (V : Sb (X ⊗ₒ Y ⊗ₒ b)) :
    q.second ((X ◁ₐ Y ◁ₐ f).pull V) ≤ (X ◁ₐ q.wire ◁ₐ f).pull (q.second V) := by
  let e := cross q.wire X a
  suffices h : e.hom.pull (q.second ((X ◁ₐ Y ◁ₐ f).pull V)) ≤
      e.hom.pull ((X ◁ₐ q.wire ◁ₐ f).pull (q.second V)) by
    simpa only [e.hom_epic.push_pull] using e.hom.push_mono h
  have switch (Z) (W : Sb (X ⊗ₒ Z ⊗ₒ b)) :
      (cross Z X a).hom.pull ((X ◁ₐ Z ◁ₐ f).pull W) =
      (Z ◁ₐ X ◁ₐ f).pull ((cross Z X b).hom.pull W) := by
    rw [← Mor.seq_pull, ← Mor.seq_pull]
    exact congrArg (fun k : Mor _ _ => k.pull W) (cross_nat ..).symm
  rw [switch,q.second_cross,q.second_cross,switch]
  exact q.after_pull _ _

lemma second_sup (U : Sb (X ⊗ₒ Y ⊗ₒ a)) (T : Sb a) :
    q.second (U ⊔ (tLeft X).sub ((tLeft Y).sub T)) =
    q.second U ⊔ (tLeft X).sub ((tLeft q.wire).sub T) := by
  apply (cross q.wire X a).hom_epic.pull_injective
  rw [(cross _ _ _).hom_epic.pull_sup,second_cross,second_cross,
    (cross _ _ _).hom_epic.pull_sup,cross_sub_r,cross_sub_r,q.after_sup_spectator]

omit [Measured S] [TensorMeasured S] in
lemma mono (U V : Sb (X ⊗ₒ a)) (h : U ≤ V) : p.after U ≤ p.after V :=
  sup_le_sup_right ((tAssoc _ _ _).hom.pull_mono ((tLeft _).sub_mono h)) _

variable (hp : len S p.bat = 1) (hq : len S q.bat = 1)
include hp hq

public lemma read_lip (U V : Sb (X ⊗ₒ Y ⊗ₒ a)) :
    p.read q l U - p.read q l V ≤ (l).sbDist V U := by
  have h {Z} (M N : Sb (Z : S)) :
      l M.quot - l N.quot ≤ (l).sbDist N M := by
    linarith only [(l).sb_add_quot M, (l).sb_add_quot N, (l).sub_le_sbDist N M]
  refine (h ..).trans ((p.lip hp ..).trans ?_)
  let e := (cross q.wire X a).hom
  calc
    _ ≤ (l).sbDist (e.pull (q.second V)) (e.pull (q.second U)) := by
      have h : e.Epic := (cross ..).hom_epic
      simpa only [h.push_pull] using (l).sbDist_push e
        (e.pull (q.second V)) (e.pull (q.second U))
    _ ≤ _ := by
      rw [second_cross,second_cross]
      exact (q.lip hq ..).trans ((l).sbDist_pull ..)

public lemma rise (f : Mor a b) (U : Sb (X ⊗ₒ Y ⊗ₒ a)) (V : Sb (X ⊗ₒ Y ⊗ₒ b)) :
    p.read q l V ≤ p.read q l U + (l).sbDist U ((X ◁ₐ Y ◁ₐ f).pull V) +
      l ((X ◁ₐ Y ◁ₐ f).range ⊔ V).quot := by
  let g := X ◁ₐ Y ◁ₐ f
  let k := p.wire ◁ₐ q.wire ◁ₐ f
  let W := p.after (q.second V)
  rw [read, ← pull_add l k W]
  apply add_le_add
  · have h : p.after (q.second (g.pull V)) ≤ k.pull W :=
      (p.mono _ _ (q.second_pull ..)).trans (p.after_pull ..)
    exact ((l).quot_anti h).trans (sub_le_iff_le_add'.mp (p.read_lip q hp hq ..))
  · have r : p.after (q.second (g.range ⊔ V)) = k.range ⊔ W := by
      unfold W k g
      rw [sup_comm,sup_comm _ (p.after _), ← left_range, ← left_range,
        second_sup, after_sup_spectator,left_range,left_range]
    let σ : Scale S ℝ := ⟨l,fun B => l B = 1,fun Z h => by rw [len_tObj,h,one_mul]⟩
    rw [← r]
    exact p.read_le q (σ := σ) hp hq _

public theorem exact_rise (f : Mor a b) (U : Sb (X ⊗ₒ Y ⊗ₒ a)) (V : Sb (X ⊗ₒ Y ⊗ₒ b))
    (h : (X ◁ₐ Y ◁ₐ f).pull V = U) :
    p.read q l V - p.read q l U ≤ l V.quot - l U.quot := by
  have x := p.rise q hp hq f U V
  have y := pull_add l (X ◁ₐ Y ◁ₐ f) V
  rw [h] at x y
  rw [Length.sbDist_self] at x
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program
