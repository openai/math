module

public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBipro
import Mathlib.Tactic.Linarith

/-!
# Peeling a Koszul layer via two changes of fee
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LatticeModifications.Sleeve

open Cube
open scoped Ac

variable {C : Ac} [Abel C] (L : Length C ℝ)

section
variable {X Y X' Y' : C}

private lemma defect_eq (S T : Sb X) :
    L (S.defect T) = L.sb S - L.sb (S ⊓ T) := by
  have z := L.sb_push_add T.proj S
  rw [T.ker_proj] at z
  exact eq_sub_of_add_eq z

private lemma defect_part (S T U V : Sb X) (s : S ≤ V) (u : U ≤ V) :
    L (S.defect T) ≤ L.sb V - L.sb U + L ((U ⊓ S).defect T) := by
  rw [defect_eq,defect_eq]
  have cost := L.sb_mono (sup_le u s)
  have meet : U ⊓ S ⊓ T ≤ S ⊓ T := inf_le_inf inf_le_right le_rfl
  linarith [L.modular U S,L.sb_mono meet]

lemma defect_back (p : Mor X Y) (U : Sb X) (T : Sb Y) :
    L ((p.push U).defect T) = L.sb U - L.sb (U ⊓ p.pull T) := by
  have z := L.sb_push_add (p ≫ₐ T.proj) U
  rw [Mor.ker_seq,T.ker_proj,Mor.seq_push] at z
  exact eq_sub_of_add_eq z


/-- Local form. In the commutative square

    X --d--> X'
    p        p'
    ↓        ↓
    Y --e--> Y'

assume ker d hits T via p, and U ≤ X maps to S ≤ Y and U' ≤ X'.
The gap at Y costs at most the failure of U to cover S plus the failure
of U' to survive in Y'. -/
lemma peelLocal (p : Mor X Y) (d : Mor X X') (e : Mor Y Y') (p' : Mor X' Y')
    (S T : Sb Y) (U : Sb X) (U' : Sb X')
    (comm : d ≫ₐ p' = p ≫ₐ e) (ker : p.push d.ker ≤ T)
    (hor : d.push U ≤ U') (vert : p.push U ≤ S) :
    L ((S ⊓ e.ker).defect T) ≤ L.sb S - L.sb (p.push U) + (L.sb U' - L.sb (p'.push U')) := by
  apply (defect_part L _ _ _ _ inf_le_left vert).trans
  apply add_le_add le_rfl
  rw [← inf_assoc, inf_eq_left.mpr vert, ← Mor.push_inf_pull]
  let R := U ⊓ p.pull e.ker
  calc
    L ((p.push R).defect T) = L.sb R - L.sb (R ⊓ p.pull T) := defect_back L ..
    _ ≤ L.sb R - L.sb (R ⊓ d.ker) := by
      exact sub_le_sub le_rfl (L.sb_mono (inf_le_inf le_rfl (p.push_le_iff.mp ker)))
    _ = L.sb (d.push R) := (eq_sub_of_add_eq (L.sb_push_add d R)).symm
    _ ≤ L.sb (U' ⊓ p'.ker) := by
      apply L.sb_mono
      refine le_inf ((d.push_mono inf_le_left).trans hor) ?_
      rw [Mor.push_le_iff, ← Mor.ker_seq, comm, Mor.ker_seq]
      exact inf_le_right
    _ = _ := eq_sub_of_add_eq ((add_comm ..).trans (L.sb_push_add p' U'))

end

variable {n : ℕ} {X Y Z : Vtx n → C}
    (d : ∀ s t, Edge s t → Mor (X s) (X t))
    (e : ∀ s t, Edge s t → Mor (Y s) (Y t))
    (c : ∀ s t, Edge s t → Mor (Z s) (Z t))
    (p : ∀ s, Mor (X s) (Y s))
    (q : ∀ s, Mor (Z s) (X s))

omit [Abel C] in
private lemma diffs (comm : ∀ s t ε, d s t ε ≫ₐ p t = p s ≫ₐ e s t ε) (k) :
    diff X d k ≫ₐ bipro.map (fun s => p s) =
    bipro.map (fun s : Layer n k => p s) ≫ₐ diff Y e k := by
  refine bipro.ext fun t s => ?_
  rw [bipro.entry_seq_map,bipro.entry_map_seq,entry_diff,entry_diff]
  by_cases h : Edge s.val t.val
  · rw [inc_edge h, inc_edge h]
    generalize sign _ _ = i
    induction i using Int.induction_on with
    | zero => simp
    | succ _ ih => simp only [add_smul, one_smul, Mor.add_seq, Mor.seq_add, comm,ih]
    | pred _ ih => simp only [sub_smul, one_smul, Mor.sub_seq, Mor.seq_sub, comm,ih]
  · simp [inc_zero h]

/-- Peeling the exact middle of three cubes. Think of Z, X as bumped
vertical fee cubes; Y is the zero-yaw cube with spread S. -/
theorem peel (S : ∀ s, Sb (Y s)) (k : ℕ)
    (pcom : ∀ s t ε, d s t ε ≫ₐ p t = p s ≫ₐ e s t ε)
    (qcom : ∀ s t ε, c s t ε ≫ₐ q t = q s ≫ₐ d s t ε)
    (small : ∀ s, (p s).range ≤ S s)
    (ks : demand X d (fun _ => ⊤) (fun _ => ⊥) k ≤
      supply X d (fun _ => ⊤) (fun _ => ⊥) k) :
    L (gap Y e S (fun _ => ⊥) k) ≤
      (∑ s : Layer n k, (L.sb (S s) - L.rk (q s ≫ₐ p s))) +
      ∑ s : Layer n (k+1), (L.rk (q s) - L.rk (q s ≫ₐ p s)) := by
  let P l := bipro.map (fun s : Layer n l => p s)
  let Q l := bipro.map (fun s : Layer n l => q s)
  let V := layerCut Y S
  have sub (l) : (P l).range ≤ V l := by
    rw [show V l = Sb.prodPi _ from rfl, bipro.range_map]
    exact Sb.prodPi_le_prodPi.mpr (fun _ => small _)
  have ker : (P k).push (diff X d k).ker ≤ supply Y e S (fun _ => ⊥) k := by
    have eq : (diff X d k).ker = demand X d (fun _ => ⊤) (fun _ => ⊥) k := by
      simp [demand,layerCut]
    rw [eq]
    apply ((P k).push_mono ks).trans
    cases k with
    | zero => simp [supply,layerCut]
    | succ k =>
      simp only [supply,layerCut,Sb.prodPi_top,Sb.prodPi_bot,bot_sup_eq]
      rw [← Mor.seq_push, diffs _ _ _ pcom, Mor.seq_push, Mor.push_top]
      exact Mor.push_mono _ (sub k)
  have hor : (diff X d k).push (Q k).range ≤ (Q (k+1)).range := by
    rw [← Mor.range_seq, ← diffs _ _ _ qcom, Mor.range_seq]
    exact Mor.push_le_range ..
  have vert : (P k).push (Q k).range ≤ V k :=
    ((P k).push_le_range _).trans (sub k)
  have loc := peelLocal L _ _ _ _ _ _ _ _ (diffs _ _ _ pcom k) ker hor vert
  simpa [gap,demand,V,layerCut,P,Q,← Mor.range_seq,bipro.push_prodPi,
    bipro.range_map,L.sb_prodPi,Finset.sum_sub_distrib,Length.rk] using loc
