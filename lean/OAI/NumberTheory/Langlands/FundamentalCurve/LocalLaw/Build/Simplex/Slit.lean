module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.SimpleAxes
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Tie
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Glide

/-!
# The slit flag on a cost simplex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

namespace Simplex
variable {F : Family D} (S : Simplex F I) (t : Tie F S.z)

/-- Scalar test as an operator on the simplex. -/
abbrev move (c) := S.test (t.slip c)

def slit (c) := (S.move t c).pre ⊥

variable {c : ℝ}

theorem slit_bot (h : c ≤ 0) : S.slit t c = ⊥ := S.legal_bot.zero _ (t.zero h)

theorem slit_mono : Monotone (S.slit t) :=
  fun _ _ h => S.legal_bot.mono _ _ rfl rfl (t.mono h)

theorem slit_swap (c) : S.slit t.swap c = S.slit t c := by
  rcases le_total c 0 with h|h
  · rw [S.slit_bot _ h, S.slit_bot _ h]
  · unfold slit move
    rw [← t.rev h,S.legal_bot.rev]

theorem glide (hc : 0 ≤ c) (r : Vec I) (e : Agree r S.z t.x) :
    F.Glide (t.slip c) S.w S.z r c (2*S.T) := by
  simpa only [S.cap] using (t.spec hc).glide F t.xi t.yj S.w r e

theorem move_U (hc : 0 ≤ c) {s} (hs : s+c ≤ S.T) :
    (S.move t c).img (S.U.cut (s+c)) = S.U.cut s := by
  apply RankIcc.ext
  rw [move,test,Ideal.img_val,S.U_val,S.U_val,min_eq_left hs,
    min_eq_left ((le_add_of_nonneg_right hc).trans hs)]
  exact ((t.spec hc).shift F t.xi t.yj S.w s).antisymm
    ((S.glide t hc S.z (fun _ _ => rfl)).cover s (by linarith [S.pos]))

theorem move_top (hc : 0 ≤ c) :
    (S.move t c).img ⊤ = S.U.cut (S.T-c) := by
  rw [← S.move_U t hc (by linarith), sub_add_cancel,S.U_top le_rfl]

theorem move_pre (hc : 0 ≤ c) (s) :
    (S.move t c).pre (S.U.cut s) = S.U.cut (s+c) ⊔ S.slit t c := by
  rcases le_total (s+c) S.T with h|h
  · have e := pre_sup (S.move t c) (S.U.cut (s+c)) ⊥
    rw [sup_bot_eq,S.move_U t hc h] at e
    exact e
  rw [S.U_top h,top_sup_eq]
  exact top_unique (((S.move t c).gc ..).mp (by rw [S.move_top t hc]; exact S.U.mono (by linarith)))

theorem slit_Y (hc : 0 ≤ c) (s) :
    S.slit t c ⊓ (S.Y t.x).cut s ≤ S.U.cut (s+c) := by
  apply S.U.regular.at_le
  intro a h
  obtain ⟨r,d,k⟩ := S.Y_le t.x s (by linarith : s < a-c)
  apply (inf_le_inf le_rfl k).trans
  rw [U,S.cut,S.cut,le_chop,RankIcc.val_inf]
  change (_ ⊓ _) ⊓ (_ ⊓ _) ≤ _
  have b := (S.glide t hc r d).kernel (a-c)
  rw [sub_add_cancel] at b
  exact (inf_le_inf inf_le_left inf_le_left).trans b

theorem slit_rank (c) : rk (S.slit t c) = rk ((S.X t.x).cut c) := by
  rcases le_total c 0 with h|h
  · rw [S.slit_bot _ h, S.X_bot _ h]
  apply add_right_cancel (b := rk (S.U.cut (S.T-c)))
  rw [S.X_rank _ t.xi h, ← S.move_top t h,slit,rk_null,rk_bot,add_zero]
  rfl

theorem slit_full : FullCuts (A := S.G) (S.slit t) where
  mono := S.slit_mono t
  right c := by
    apply ((S.X t.x).regular.right c).congr'
    filter_upwards [self_mem_nhdsWithin] with d (h : c < d)
    rw [gap_of_le ((S.X t.x).mono h.le),gap_of_le (S.slit_mono t h.le),
      S.slit_rank,S.slit_rank]
  bot := (eventually_le_atBot 0).mono fun _ h => S.slit_bot t h
  top := (eventually_ge_atTop S.T).mono fun _ h =>
    eq_of_le_of_rk_ge le_top (by rw [S.slit_rank,S.X_top _ t.xi h])

def B : Flag S.G := (S.slit_full t).flag

@[simp] theorem B_cut (c) : (S.B t).cut c = S.slit t c := FullCuts.cut _ _

@[simp] theorem B_swap : S.B t.swap = S.B t := Flag.eq (by simp [slit_swap])

end Simplex
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
