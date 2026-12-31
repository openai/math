module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # The intersection rule on disjoint words -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Filter Topology TimeGroup
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

/-- Any rational operator supported on two disjoint words is scalar. -/
def Scores.PureScalar {W : Type} {P : Pool W} (d : Model k P) (s : Scores A d.R) : Prop :=
  ∀ x, s.rat x → ∀ I J, x ∈ d.onWord I → x ∈ d.onWord J → Disjoint I J →
    ∃ c, x = algebraMap k d.R c

namespace Wires

open CategoryTheory.Langlands

/-- Elementary tensor criteria used in proving PureScalar. -/
structure PurePair (W : Wires A k) : Prop where
  discrete {X Y : W.C} {f : Mor X X} {g : Mor Y Y} :
    0 < W.size Y → f ▷ₐ Y = X ◁ₐ g → W.score.rank f < W.size X → f = 0
  descent {X Y : W.C} {f : Mor X X} {g : Mor Y Y} :
    0 < W.size X → 0 < W.size Y → W.score.Clear f → f ▷ₐ Y = X ◁ₐ g → ∃ c, f = W.scalar c X

variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d} {s : Scores A d.R}

theorem PurePair.scalar (h : W.PurePair) {X Y : W.C} {f : Mor X X} {g : Mor Y Y}
    (hx : 0 < W.size X) (hy : 0 < W.size Y)
    (hf : W.score.rat f) (hg : W.score.rat g) (e : f ▷ₐ Y = X ◁ₐ g) :
    ∃ c, f = W.scalar c X := by
  let z (t : ℝ) : G.Z := (Multiplicative.ofAdd t, 1)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 1) :=
    (show Continuous z by unfold z; fun_prop).continuousAt.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, small⟩ := (eventually_mem_nhdsWithin.and
    (((W.score.tendsto_tr hf).comp hz).eventually (gt_mem_nhds hx))).exists
  have i : W.score.tr (z t) f = f := by
    apply sub_eq_zero.mp
    refine h.discrete (g := W.score.tr (z t) g - g) hy ?_ small
    rw [sub_tMap, tMap_sub, ← (W.whisker Y hy).tr _ hf, ← (W.whiskerL X hx).tr _ hg, e]
  have m := W.score.height_tr (z t) hf
  rw [i] at m
  have ne : scale (z t) ≠ 1 := (Real.one_lt_exp_iff.mpr ht).ne'
  have k : W.score.height f = 0 := by
    by_contra h'
    exact ne (mul_right_cancel₀ h' (m.symm.trans (one_mul _).symm))
  exact h.descent hx hy ⟨hf,k⟩ e

theorem Frame.Good.pureScalar (h : F.Good s) (q : W.PurePair) : Scores.PureScalar d s := by
  intro x hr I J hx hy hd
  obtain ⟨u,rfl⟩ := P.exists_word I
  obtain ⟨v,rfl⟩ := P.exists_word J
  obtain ⟨f,ef⟩ := h.exists_put u hx
  obtain ⟨g,eg⟩ := h.exists_put v hy
  have hf := (h.pres u).rat_iff.mp (ef.symm ▸ hr)
  have hg := (h.pres v).rat_iff.mp (eg.symm ▸ hr)
  have e : f ▷ₐ v.obj = u.obj ◁ₐ g :=
    h.inj (u.pair v hd) (by rw [h.pair, h.pair, h.aid, h.aid, ef, eg, mul_one, one_mul])
  obtain ⟨c,rfl⟩ := q.scalar (word_pos u) (word_pos v) hf hg e
  exact ⟨c, ef.symm.trans (h.scalar ..)⟩
