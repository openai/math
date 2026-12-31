module

public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.Normalized
import OAI.NumberTheory.Langlands.Score.OverlapCost
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.SingularNumbers
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cost of an automorphism with bounded filtration loss

As in the recording argument: let D denote the difference from id.
On the cut at t, displacement is bounded by twice the rank of the
D-image minus twice the rank of D applied to the cut taken higher
by K (the loss bound). This telescope gives a d₁ bound in terms
of K and the rank of D.
-/

namespace OAI.NumberTheory.Langlands

open scoped Ac
open _root_.MeasureTheory

lemma overlap_int {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G : Score L} {d : ℝ}
    (h : ∀ t, F.ge (t+d) ≤ G.ge t) (h' : ∀ t, G.ge (t+d) ≤ F.ge t) :
    Integrable (fun t => rdist (F.ge t) (G.ge t)) := by
  rw [Score.integrable_rdist_ge_iff, Score.diffLaw, integrable_map_measure (by fun_prop)
    (by fun_prop)]
  exact (integrable_const d).mono' (by fun_prop)
    ((Score.overlap h h').mono fun p hp => by simpa using hp)

namespace IsoA

variable {C : Ac} [Abel C] [Measured C] {X : C} (e : IsoA X X)

lemma rdist_shift (U V : Sb X) (h : V ≤ U) (hv : e.hom.Sends V U) :
    let d := e.hom - aid X
    rdist U (e.sub U) ≤ 2 * rdist (d.factor.push U) (d.factor.push V) := by
  intro d
  have hd : d.push V ≤ U :=
    Mor.sends_iff_push.mp (fun x hx => by
      simp only [d, Mor.sub_apply, Mor.aid_apply]
      exact U.sub_mem (hv hx) (h hx))
  have he : e.sub U ≤ d.push U ⊔ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,hx,by simp [d]⟩
  have hr : rk (e.sub U) = rk U := (len C).sb_push_monic e.hom_monic U
  have hc : gap U (e.sub U) = gap (e.sub U) U := by rw [gap, gap, inf_comm, hr]
  rw [rdist, hc, ← two_mul]
  refine mul_le_mul_of_nonneg_left ((gap_mono_left he U).trans ?_) (by norm_num)
  rw [gap_eq, sup_assoc, sup_idem, ← gap_eq]
  apply (gap_anti_right hd _).trans
  refine (gap_le_rdist ..).trans ?_
  have hh (T) : rk (d.push T) = rk (d.factor.push T) := by
    rw [show d.push T = d.range.incl.push (d.factor.push T) by
      rw [← Mor.seq_push, d.factor_incl]]
    exact (len C).sb_push_monic d.range.incl_monic _
  rw [rdist_comm (d.push U), rdist_comm (d.factor.push U),
    rdist_of_le (d.push_mono h), rdist_of_le (d.factor.push_mono h), hh, hh]

variable [LengthComplete C] (F : Score (Sb X)) {K : ℝ}

public lemma d1_shift (hk : 0 ≤ K)
    (h : ∀ t, e.hom.Sends (F.ge (t+K)) (F.ge t)) :
    F.d1 (e.score F) ≤ 2 * ((len C).rk (e.hom - aid X) * K) := by
  let d := e.hom - aid X
  let G := d.factor_epic.pushScore F
  let H := G.addConst (-K)
  have hg (t) : H.ge t = G.ge (t+K) := by simp [H]
  have hh (t) : H.ge (t+K) ≤ G.ge t := by rw [hg]; exact G.ge_antitone (by linarith)
  calc
    _ ≤ 2 * G.d1 H := by
      rw [Score.d1_eq_integral, Score.d1_eq_integral, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ => rdist_nonneg ..)
        ((overlap_int (fun t => (hg t).ge) hh).const_mul 2) (.of_forall fun t => ?_)
      dsimp only
      rw [hg, ge_score]
      exact e.rdist_shift _ _ (F.ge_antitone (by linarith)) (h t)
    _ ≤ _ := by
      have z := Score.d1_le_of_overlap (fun t => (hg t).ge) hh
      rw [Sb.rk_top] at z
      exact mul_le_mul_of_nonneg_left z (by norm_num)

public lemma nd2_shift (hk : 0 ≤ K)
    (h : ∀ t, e.hom.Sends (F.ge (t+K)) (F.ge t))
    (h' : ∀ t, e.inv.Sends (F.ge (t+K)) (F.ge t))
    {ε : ℝ} (he : 0 ≤ ε) (hr : (len C).rk (e.hom - aid X) ≤ ε * len C X) :
    F.nd2 (e.score F) ^ 2 ≤ 2 * K ^ 2 * ε := by
  rw [Score.nd2_sq_eq, Sb.rk_top]
  rcases ((len C).nonneg X).eq_or_lt with hz | hz
  · rw [← hz, div_zero]
    positivity
  rw [div_le_iff₀ hz]
  calc
    _ ≤ F.d1 (e.score F) * K := by
      apply Score.d2_sq_le_of_overlap
      · intro t
        rw [ge_score]
        exact fun x hx => (e.mem_sub ..).mpr (h' t hx)
      · intro t
        rw [ge_score]
        exact Mor.sends_iff_push.mp (h t)
    _ ≤ 2 * ((len C).rk (e.hom - aid X) * K) * K :=
        mul_le_mul_of_nonneg_right (e.d1_shift F hk h) hk
    _ ≤ 2 * (ε * len C X * K) * K := by gcongr
    _ = _ := by ring

end IsoA
end OAI.NumberTheory.Langlands
