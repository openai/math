module

public import OAI.NumberTheory.Langlands.AutLevel

/-!
# Continuity on levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

namespace HilbRep

variable {π : HilbRep (MGL n (Adele F))}

lemma continuous_on_level {E : Type*} [TopologicalSpace E] {ℓ : π.ASmooth → E}
    (h : ∀ d : ℕ, 0 < d → Continuous (fun v : π.aLevel d => ℓ v))
    {m : ℕ} (hm : 0 < m) :
    Continuous (fun p : π.aLevel m × G => ℓ (π.aρ p.2 p.1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨v, g⟩
  obtain ⟨S, hS, hSg⟩ := exists_compact_mem_nhds g
  obtain ⟨d, hd, hmap⟩ := exists_level_mapsTo hm hS
  let U : Set (π.aLevel m × G) := Prod.snd ⁻¹' S
  have hc : ContinuousOn (fun p : π.aLevel m × G => ℓ (π.aρ p.2 p.1)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (h d hd).comp
      ((π.continuous_aρ_apply continuous_subtype_val.snd
        continuous_subtype_val.fst.subtype_val).subtype_mk
          (fun p : U => hmap π _ p.property p.val.1.property))
  exact hc.continuousAt (continuous_snd.continuousAt hSg)

lemma IsSobolev.continuous {d C ℓ} (h : π.IsSobolev d C ℓ)
    {m : ℕ} (hm : 0 < m) :
    Continuous (fun v : π.aLevel m => ℓ v) := by
  let T := ℓ.comp (π.aLevel m).subtype
  change Continuous T
  refine continuous_of_continuousAt_zero T ?_
  rw [ContinuousAt, map_zero]
  refine squeeze_zero_norm (a := fun v : π.aLevel m => C * m ^ d * π.aSemi d v)
    (fun v => h m hm v v.property) ?_
  simpa only [Pi.mul_apply, Function.comp_apply, Submodule.coe_zero, map_zero, mul_zero] using!
    (continuous_const (y := C * m ^ d) |>.mul
      ((π.continuous_aSemi d).comp continuous_subtype_val)).tendsto (0 : π.aLevel m)

end HilbRep

namespace AutoRealization

variable {π : HilbRep (MGL n (Adele F))} (r : AutoRealization π) {m : ℕ}

lemma continuous_eval (hm : 0 < m) :
    Continuous (fun v : π.aLevel m => r.eval v) := by
  obtain ⟨_, _, _, h⟩ := r.bound
  exact h.continuous hm

lemma continuous_level (hm : 0 < m) :
    Continuous (fun p : π.aLevel m × G => r.form p.1 p.2) :=
  HilbRep.continuous_on_level (fun _ => r.continuous_eval) hm

lemma continuous (v : π.ASmooth) : Continuous (r.form v) := by
  obtain ⟨m, hm, hv⟩ := π.exists_level v
  have hc := (r.continuous_level hm).comp
    ((continuous_const (y := (⟨v, hv⟩ : π.aLevel m))).prodMk continuous_id)
  exact hc

/-- Evaluation at g restricted to a level. -/
def formLevel (hm : 0 < m) (g : G) : π.aLevel m →L[ℂ] ℂ where
  toLinearMap := r.eval.comp ((π.aρ g).toLinearMap.comp (π.aLevel m).subtype)
  cont := by
    have hc := (r.continuous_level hm).comp (continuous_id.prodMk (continuous_const (y := g)))
    exact hc

lemma formLevel_apply (hm : 0 < m) (g : G) (v) :
    r.formLevel hm g v = r.form v g := rfl

end AutoRealization

end OAI.NumberTheory.Langlands
