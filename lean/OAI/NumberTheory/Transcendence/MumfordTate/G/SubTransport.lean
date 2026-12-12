module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
public import OAI.NumberTheory.Transcendence.Groups.RSys.Transport
import OAI.NumberTheory.Transcendence.Groups.RSys.Graph
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup

/-!
# Transport on subobjects

If a class of conjugacies transports subobjects, it transports morphisms.
Moreover, when also closed under matches, we can construct conjugate objects
by transport along subquotient presentations.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix Function

variable {K L : IntermediateField ℚ ℂ} {I J E : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {σ : GalC}
variable {X : RSys K I n} {Y : RSys L J n} {c : E → GL n ℂ}
  {X' : RSys K I m} {Y' : RSys L J m} {c' : E → GL m ℂ}

/-- The bridge takes subobjects to subobjects,
and every additional transport takes them to the same subobjects. -/
def SubTransport (σ : GalC) : MatchPred K I L J E :=
  fun _ _ _ X Y c => ∀ ⦃U⦄, X.IsSub U →
    let V := glSub (X.bridge Y σ) U
    Y.IsSub V ∧ twistSub σ (X.dRSub U) = Y.dRSub V ∧
    ∀ e, glSub (c e) U = V

lemma Transport.subTransport (h : Transport σ X Y c X.group Y.group) :
    SubTransport σ X Y c := by
  intro U hU
  obtain ⟨hr, hs⟩ := isSub_iff_group.mp hU
  obtain ⟨hr', hs', ht⟩ := h.subspace hr hs
  exact ⟨isSub_iff_group.mpr ⟨hr', hs'⟩, ht⟩

lemma matchedHom_of_sum
    (h : SubTransport σ (X.sum X') (Y.sum Y') (fun e => glSum (c e, c' e)))
    {f} (hf : X.IsHom X' f) :
    MatchedHom σ X Y c X' Y' c' f
      ((X'.bridge Y' σ).val * f * (X.bridge Y σ)⁻¹.val) := by
  obtain ⟨hs, hd, he⟩ := h (isSub_matGraph_iff.mpr hf)
  rw [sum_bridge, glSub_matGraph] at hs hd
  rw [dRSub_matGraph, dRSub_matGraph, twistSub_matGraph] at hd
  refine ⟨hf, isSub_matGraph_iff.mp hs, matGraph_injective hd, fun e => ?_⟩
  symm
  rw [← glSub_matGraph_iff, he, sum_bridge, glSub_matGraph]

lemma SubTransport.mono (ht : SubTransport σ X' Y' c') (hσ : ConjugateField σ K L)
    {f} (hf : X.IsHom X' f) (hi : Injective f.mulVec) :
    ∃ Y : RSys L J n, ∃ c g, MatchedHom σ X Y c X' Y' c' f g := by
  let V := glSub (X'.bridge Y' σ) f.mulVecLin.range
  obtain ⟨hs, hd, he⟩ := ht hf.range
  rw [dRSub_range X X', twistSub_range] at hd
  have hv : Module.finrank ℂ V = Fintype.card n :=
    (finrank_glSub ..).trans ((injective_mulVec_iff_rank f).mp hi)
  obtain ⟨g, hr, hi', hg⟩ := hs.defined.exists_minj_range hv
  have hid : Injective (twist σ (X.dR X' f)).mulVec :=
    (injective_mulVec_iff_rank _).mpr (by
      change Module.finrank ℂ (LinearMap.range (mulVecLin _)) = _
      rw [hd, finrank_dRSub]
      exact hv)
  rw [← hg] at hs hd
  obtain ⟨Y, hy, hy'⟩ := exists_mono_dR hr (hσ.isRationalPoint hf.rat_dR) hi' hid hd.symm hs.stable
  choose c hc using fun e => exists_msq_of_glSub_range hi hi' ((he e).trans hg.symm)
  exact ⟨Y, c, g, hf, hy, hy'.symm, fun e => (hc e).symm⟩

lemma SubTransport.dual (ht : SubTransport σ X Y c) :
    SubTransport σ X.dual Y.dual (fun e => glDual (c e)) := by
  intro U hU
  obtain ⟨hs, hd, he⟩ := ht hU.dual
  dsimp only
  rw [dual_bridge, ← dotPerp_dotPerp U, ← dotPerp_glSub]
  exact ⟨hs.dual,
    by rw [dRSub_dotPerp, dRSub_dotPerp, twistSub_dotPerp, hd],
    fun e => by rw [← dotPerp_glSub, he]⟩

lemma SubTransport.epi (ht : SubTransport σ X Y c) (hσ : ConjugateField σ K L)
    {f} (hf : X.IsHom X' f) (hs : Surjective f.mulVec) :
    ∃ Y' : RSys L J m, ∃ c' g, MatchedHom σ X Y c X' Y' c' f g := by
  obtain ⟨_, _, _, hm⟩ := ht.dual.mono hσ hf.dual (minj_transpose.mpr hs)
  exact ⟨_, _, _, hm.dual⟩

lemma Matches.exists_of_subquotient {B : MatchPred K I L J E}
    (hm : Matches σ B X Y c) (hσ : ConjugateField σ K L)
    (ht : ∀ {u : Type} [DecidableEq u] [Fintype u] {U : RSys K I u} {V d},
      Matches σ B U V d → SubTransport σ U V d)
    (hs : X'.Subquotient X) :
    ∃ Y' : RSys L J m, ∃ c', Matches σ B X' Y' c' := by
  obtain ⟨_, _, _, _, hf, hi, hg, hs⟩ := hs
  obtain ⟨_, _, _, hmf⟩ := (ht hm).mono hσ hf hi
  have hm' := hm.mono' hmf hi
  obtain ⟨_, _, _, hmg⟩ := (ht hm').epi hσ hg hs
  exact ⟨_, _, hm'.epi' hmg hs⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
