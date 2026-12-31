module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative.Fields
public import OAI.NumberTheory.Langlands.Prolong
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.ClosureHom.Abs
import OAI.NumberTheory.Langlands.GaloisDense
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous

/-!
# The localization condition does not depend on which squares are tested
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative

open GW Function _root_.Topology

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable (s : ClosureHom F E)
variable (v : Place F) (f : ClosureHom F v.Comp)

structure Square where
  w : Place E
  t : ClosureHom E w.Comp
  ht : t.base = algebraMap E w.Comp
  g : ClosureHom v.Comp w.Comp
  hg : Continuous g.base
  h : g.comp f = t.comp s

open LocalWeil

lemma Square.range {s : ClosureHom F E} {v : Place F} {f : ClosureHom F v.Comp}
    (sq : Square s v f) (hf : f.base = algebraMap F v.Comp) (z) :
    z ∈ Set.range (LocalWeil.map sq.g sq.hg) ↔
    f.galMap (toGalois _ z) ∈ Set.range s.galMap := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [toGalois_map, ← ClosureHom.comp_galMap_apply, sq.h, ClosureHom.comp_galMap_apply]
    exact ⟨_, rfl⟩
  rintro ⟨τ, e⟩
  have hd : DenseRange f.base := by rw [hf]; exact v.denseRange
  have hn (x) : ‖sq.t.bar (s.bar x)‖ = ‖f.bar x‖ := by
    change ‖(sq.t.comp s).bar x‖ = _
    rw [← sq.h]
    exact (sq.g.isometry_bar sq.hg).norm_map_of_map_zero (map_zero _) _
  have : τ ∈ Set.range sq.t.galMap := by
    rw [sq.t.mem_range_galMap_iff_norm (by rw [sq.ht]; exact sq.w.denseRange)]
    intro y
    obtain ⟨x, rfl⟩ := (s.bijective_bar s.finite).surjective y
    rw [← s.bar_galMap, hn, hn, e]
    exact (f.mem_range_galMap_iff_norm hd _).mp ⟨_, rfl⟩ _
  obtain ⟨σ, rfl⟩ := this
  rw [← ClosureHom.comp_galMap_apply, ← sq.h, ClosureHom.comp_galMap_apply] at e
  obtain ⟨x, hx, _⟩ := map_pullback sq.g sq.hg z σ (f.galMap_injective_of_denseRange hd e.symm)
  exact ⟨x, hx⟩

/-- Nonvacuity, expressed via any curve place-system `K` for convenience. -/
theorem Square.nonempty (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    (i : ClosureHom ℚ F) (hf : f.base = algebraMap F v.Comp) :
    Nonempty (Square s v f) := by
  obtain ⟨P, rfl⟩ := Prolong.exists_loc K i v f hf
  obtain ⟨w, Q, b, hb, -⟩ := LocalArc.exists_incl P s rfl
  refine ⟨⟨w, Q.loc, Q.loc_base, b.g, b.continuous, ?_⟩⟩
  rw [b.square, hb]
  rfl

theorem loc_of_one [GlobalWeilLaws] [WeilLocalization]
    (i : ClosureHom ℚ F) (hf : f.base = algebraMap F v.Comp)
    (l : LocalWeil v.Comp →ₜ* GW i)
    (hg : ∀ w, ZF.gal _ i (l w) = f.galMap (toGalois _ w))
    (hs : ∀ {E : Type} [Field E] [NumberField E]
      (s : ClosureHom F E), ∃ sq : Square s v f,
      ∀ w (x : GW (s.comp i)), (MotionArc.incl _ s rfl).map x = l (LocalWeil.map sq.g sq.hg w) →
        classArith _ x = IdeleClass.single sq.w (LocalWeil.classArith _ w)) :
    IsWeilLocalization i v f l := by
  obtain ⟨l₀, h₀⟩ := WeilLocalization.exists_loc i v f hf
  refine (loc_iff _ _ _ hf _).mpr ⟨hg, ?_⟩
  intro L _ _ s w t ht g hc he z x hx
  obtain ⟨sq, hsq⟩ := hs s
  obtain ⟨z', ez⟩ : LocalWeil.map g hc z ∈ Set.range (LocalWeil.map sq.g sq.hg) :=
    (sq.range hf _).mpr ((Square.range (s := s) ⟨w, t, ht, g, hc, he⟩ hf _).mp ⟨_, rfl⟩)
  rw [← ez] at hx
  rw [hsq z' x hx]
  let a := MotionArc.incl (ι := i) GlobalWeilCompact s rfl
  obtain ⟨l', -, hl⟩ := h₀.restrict a w t ht g hc he
  refine Eq.trans ?_ (h₀.square a w t ht g hc he z _ (hl z))
  exact (h₀.square a sq.w sq.t sq.ht sq.g sq.hg sq.h z' (l' z) (by rw [ez, hl])).symm

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative
