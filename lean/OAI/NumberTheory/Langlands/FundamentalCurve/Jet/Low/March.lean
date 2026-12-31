module

public import OAI.NumberTheory.Langlands.LieInstance
public import OAI.NumberTheory.Langlands.Profile.Edge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Stairs


/-!
# Edge telescoper
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open LieTheory.Langlands

open Filter Topology TimeGroup

open Diffusion
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
variable {f a b : Profile G} {E : Profile G → ℝ≥0∞} {F : Diffusion.Frame G}


omit [Group G] [BorelSpace G] [IsCompactLie G] in
private theorem clip_outside
    (ab : a ≤ b) (h : ∀ x, a x < b x → f x = 0) :
    f ⊓ a = f ⊓ b := by
  ext x
  rw [Profile.inf_apply, Profile.inf_apply]
  rcases (ab x).eq_or_lt with e|e
  · rw [e]
  · rw [h x e, inf_eq_left.mpr (a.nonneg_apply x), inf_eq_left.mpr (b.nonneg_apply x)]

variable (s : Stairs F E f)

theorem march {D : Profile G → Prop} (ok : ∀ a : Profile G, Smooth a → D (f ⊓ a))
    {q : Profile G → ℝ} {h : ℝ} (hw : 0 ≤ h)
    (bound : ∀ z ∈ tsupport f, ∀ᶠ j in Profile.edge D z, ∀ a b : Profile G,
      j = (f ⊓ a, f ⊓ b) → Smooth a → Smooth b → a ≤ b → ∀ m, b ≤ s.f m →
        q (f ⊓ b) - q (f ⊓ a) ≤ h*(E a).toReal) :
    q f ≤ q 0 := by
  suffices hc : s.CanClimb h (fun a => q (f ⊓ a) + h*(E a).toReal) by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨m,k⟩ := (hc.climb hw ε hε).exists
    have ez : E 0 = 0 := by simpa using s.wave.smul 0 0
    rw [inf_eq_left.mpr (s.dom m), ez, inf_eq_right.mpr (show 0 ≤ f from bot_le),
      ENNReal.toReal_zero] at k
    linarith only [k, mul_nonneg hw (E (s.f m)).toReal_nonneg]

  constructor
  · intro z hz r
    obtain ⟨U,hU,d,hd,g⟩ := bound z hz
    refine ⟨{p | p.1 ∈ U ∧ p.2.2 - p.2.1 < d},
      inter_mem ((continuous_fst.tendsto _) hU)
        ((continuous_snd.snd.sub continuous_snd.fst).tendsto _ (gt_mem_nhds (by simpa))), ?_⟩
    rintro a b ha hb ab ⟨m,bm⟩ hit
    have step (x) : ((f ⊓ b) - (f ⊓ a)) x ≤ b x - a x := by
      rw [Profile.sub_apply, Profile.inf_apply, Profile.inf_apply, sup_le_iff]
      refine ⟨?_, sub_nonneg.mpr (ab x)⟩
      rcases le_total (f x) (a x) with h|h
      · rw [inf_eq_left.mpr h]
        exact (sub_nonpos.mpr inf_le_left).trans (sub_nonneg.mpr (ab x))
      · rw [inf_eq_right.mpr h]
        exact sub_le_sub_right inf_le_right _
    have hu : Function.support ((f ⊓ b) - (f ⊓ a)) ⊆ U := fun x hx =>
      (hit x (sub_pos.mp (((Profile.nonneg _ x).lt_of_ne (Ne.symm hx)).trans_le (step x)))).1
    have bd (x) : ((f ⊓ b) - (f ⊓ a)) x ≤ d := by
      apply (step x).trans
      rcases (ab x).eq_or_lt with e|e
      · rw [e, sub_self]; exact hd.le
      · exact le_of_lt (hit x e).2

    have k := g _ _ (ok _ ha) (ok _ hb) (inf_le_inf_left _ ab) hu bd
    linarith only [k _ _ rfl ha hb ab m bm]
  · intro a b _ _ ab _ hit
    dsimp only
    rw [clip_outside ab (show ∀ x, a x < b x → f x = 0 from hit)]
    linarith only [mul_nonneg hw (E a).toReal_nonneg]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
