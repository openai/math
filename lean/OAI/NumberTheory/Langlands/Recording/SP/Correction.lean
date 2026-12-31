module

public import OAI.NumberTheory.Langlands.Recording.SP.Palette
public import OAI.NumberTheory.Langlands.Recording.Ease
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Row-selected correction
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP
open scoped BigOperators
universe u

open Score

variable {I : Type} [Fintype I] [DecidableEq I] {S : Type} [Fintype S] {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C]

private theorem comm_ease {Y : C} (u v : IsoA Y Y) (F : Score (Sb Y))
    (h : v.trans u = u.trans v) (L : ℝ) :
    u.score (ease v L F) = ease v L (u.score F) := by
  rw [ease,IsoA.score,RankHom.mapScore_map2,ease]
  change (u.score F).map2 (u.score (v.score F)) _ _ = _
  rw [← IsoA.trans_score,h,IsoA.trans_score]

private theorem diag_score {Y : C} (u : IsoA Y Y) (F : Score (Sb Y))
    (J : Type) [Finite J] :
    (u.score F).diag J = (iso (fun _ => u)).score (F.diag J) := by
  apply Score.ext; funext t
  rw [Score.ge_diag,IsoA.ge_score,IsoA.ge_score,Score.ge_diag]
  ext
  simp [IsoA.mem_sub]

variable {X : S → C}

private theorem wire_ease [HasEase.{u}] {J : Type} [Finite J] {F : Score (Sb (bipro X))}
    (hf : F.L2) (g : S → Bool) {L : ℝ} (hl : 0 ≤ L) (p : S → Perm J) :
    wireCost (ease (signFlip X g) L F) p ≤ wireCost F p := by
  let v := iso (fun _ : J => signFlip X g)
  let w := wire X p
  have d : (ease (signFlip X g) L F).diag J = ease v L (F.diag J) := by
    rw [ease,ease, ← diag_score]
    exact RankHom.mapScore_map2 ..
  have h : v.trans w = w.trans v := by
    exact IsoA.ext (Mor.ext fun _ => el_ext fun _ => el_ext fun _ => by simp [v,w])
  have hv := HasEase.spec v rfl hl
  have a : (F.diag J).L2 := hf.mapScore _
  rw [wireCost,d,comm_ease w v _ h]
  exact hv.nd2 a (a.mapScore _)

variable (p : S → Perm I)

/-- List traversed right to left. -/
def sweep (L : ℝ) (F : Score (Sb (bipro X))) (U : Finset I) :
    List (I × I) → Score (Sb (bipro X))
  | [] => F
  | (i,j) :: l =>
      if i ∈ U then ease (signFlip X (hit p i j)) L (sweep L F U l)
      else sweep L F U l

variable [HasEase.{u}] {L : ℝ} (hl : 0 ≤ L) {F : Score (Sb (bipro X))}
    (hf : F.InRange (-1) 1) (U : Finset I)

section
omit [Fintype I]

omit [HasEase.{u}] in
theorem finite_sweep (hs : F.FiniteStep) (l : List (I × I)) :
    (sweep p L F U l).FiniteStep := by
  induction l with
  | nil => exact hs
  | cons a _ ih =>
    rw [sweep]
    split
    · exact ih.map2 (ih.mapScore _) _ _
    · exact ih

include hl hf

theorem range_sweep (l : List (I × I)) :
    (sweep p L F U l).InRange (-1) 1 := by
  induction l with
  | nil => exact hf
  | cons a _ ih =>
    rw [sweep]
    split
    · exact (HasEase.spec _ rfl hl).range ih
    · exact ih

theorem near_sweep {δ} (h : Near p U F δ) (l : List (I × I)) :
    F.nd2 (sweep p L F U l) ≤ 2*δ := by
  obtain ⟨G,hg,hd,h⟩ := h
  have hs : (sweep p L F U l).nd2 G ≤ δ := by
    induction l with
    | nil => exact hd
    | cons a l ih =>
      rcases a with ⟨i,j⟩
      rw [sweep]
      split
      · rename_i hi
        have s := HasEase.spec (signFlip X (hit p i j)) rfl hl
        rw [← s.fixs (h i hi j)]
        exact (s.nd2 (range_sweep p hl hf U l).l2 hg).trans ih
      · exact ih
  rw [two_mul]
  exact (nd2_triangle hf.l2 hg (range_sweep p hl hf U l).l2).trans
    (add_le_add hd ((nd2_comm ..).le.trans hs))

omit hf

private theorem loss_sign (F : Score (Sb (bipro X))) (i : I) (hi : i ∈ U) (j : I)
    (l : List (I × I)) (h : (i,j) ∈ l) :
    ∀ t, ((signFlip X (hit p i j)).score (sweep p L F U l)).ge (t+L) ≤
      (sweep p L F U l).ge t := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [sweep]
    rcases List.mem_cons.mp h with rfl|h
    · rw [ite_eq_left hi]
      exact (HasEase.spec _ rfl hl).loss _
    split
    · rw [comm_ease]
      · exact (HasEase.spec _ rfl hl).loss_pres (ih h)
      · rw [← signFlip_xor, ← signFlip_xor]
        exact congrArg _ (funext fun _ => Bool.xor_comm ..)
    · exact ih h

theorem loss_sweep [QLinear C] (F : Score (Sb (bipro X))) (l : List (I × I))
    (i : I) (hi : i ∈ U) (j : I) (h : (i,j) ∈ l) (t : ℝ) :
    (event X p i j).Sends ((sweep p L F U l).ge (t+L)) ((sweep p L F U l).ge t) := by
  intro x hx
  let sx := (signFlip X (hit p i j)).hom x
  let G := sweep p L F U l
  have e : event X p i j x = (2⁻¹:ℚ) • (x-sx) := by
    refine el_ext fun s => ?_
    by_cases hs : p s i = j <;> simp [sx,hit,proj_event,hs, ← two_smul ℚ]
  rw [e]
  refine (G.ge t).qsmul_mem _ ((G.ge t).sub_mem
    (G.ge_antitone (le_add_of_nonneg_right hl) hx) (loss_sign p hl U F i hi j l h t ?_))
  rw [IsoA.ge_score, IsoA.mem_sub]
  simpa [sx]

end

include hl hf

theorem cost_sweep (l : List (I × I)) : bitCost (sweep p L F U l) p ≤ bitCost F p := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [sweep]
    split
    · exact (wire_ease (range_sweep p hl hf U l).l2 _ hl _).trans ih
    · exact ih

end OAI.NumberTheory.Langlands.Recording.SP
