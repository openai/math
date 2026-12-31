module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Induced
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic

/-! # Good scores on a sound frame -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Sound

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d}

theorem extend_pres (h : F.Sound) (u v : P.Word) (hu : u.rows ⊆ v.rows) :
    ∃ (a : ℝ) (i : Mor u.obj u.obj → Mor v.obj v.obj),
      W.score.Pres W.score a i ∧
      a * (W.size v.obj)⁻¹ = (W.size u.obj)⁻¹ ∧
      ∀ f, F.put u f = F.put v (i f) := by
  obtain ⟨Y,e,hy,he,eq⟩ := h.extend u v hu
  refine ⟨_, _, (W.whisker Y hy).trans (W.transport he he), ?_, eq⟩
  rw [← W.size_iso e, W.size_tensor, mul_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hy.ne',
    one_mul]

theorem good_induced (h : F.Sound) : F.Good F.induced := by
  classical
  choose v g put using h.cover
  let s : Scores A d.R :=
    { rat x := W.score.rat (g x)
      rank x := W.score.rank (g x) * (W.size (v x).obj)⁻¹
      height x := W.score.height (g x) * (W.size (v x).obj)⁻¹
      tr z x := F.put (v x) (W.score.tr z (g x))
      tan p x := F.put (v x) (W.score.tan p (g x))
      depth p x := W.score.depth p (g x)
      q p t x := W.score.q p t (g x) * (W.size (v x).obj)⁻¹ }
  refine F.good_induced_of_exists ⟨s, h, fun u => ?_⟩
  have compat (f) (x : d.R) (hx : F.put u f = x) :
      s.rank x = W.score.rank f * (W.size u.obj)⁻¹ ∧
      (s.rat x ↔ W.score.rat f) ∧
      (W.score.rat f →
        s.height x = W.score.height f * (W.size u.obj)⁻¹ ∧
        (∀ p, s.depth p x = W.score.depth p f) ∧
        (∀ z, s.tr z x = F.put u (W.score.tr z f))) ∧
      (∀ p, W.score.StrictAt p f →
        s.tan p x = F.put u (W.score.tan p f) ∧
        ∀ t, s.q p t x = W.score.q p t f * (W.size u.obj)⁻¹) := by
    obtain ⟨w,ew⟩ := P.exists_word (u.rows ∪ (v x).rows)
    obtain ⟨a,i,hi,ha,ei⟩ := h.extend_pres u w (ew.symm ▸ Finset.subset_union_left)
    obtain ⟨b,j,hj,hb,ej⟩ := h.extend_pres (v x) w (ew.symm ▸ Finset.subset_union_right)
    have e : i f = j (g x) := h.inj w (by rw [← ei, ← ej, hx, put])
    dsimp only [s]
    rw [← ha, ← hb]
    refine ⟨?_, ?_, fun hf => ?_, fun p hf => ?_⟩
    · rw [← mul_assoc, ← hj.rank, ← e, hi.rank, mul_assoc]
    · rw [← hj.rat_iff, ← e, hi.rat_iff]
    · have hg : W.score.rat (g x) := hj.rat_iff.mp (e ▸ hi.rat hf)
      refine ⟨?_, fun p => ?_, fun z => ?_⟩
      · rw [← mul_assoc, ← hj.height hg, ← e, hi.height hf, mul_assoc]
      · rw [← hj.depth p hg, ← e, hi.depth p hf]
      · rw [ei, ej, ← hj.tr z hg, ← e, hi.tr z hf]
    · have hg : W.score.StrictAt p (g x) := hj.strictAt_iff.mp (e ▸ hi.strictAt hf)
      constructor
      · rw [ei, ej, ← hj.tan hg, ← e, hi.tan hf]
      · intro t
        rw [← mul_assoc, ← hj.q t hg, ← e, hi.q t hf, mul_assoc]
  exact
    { pos := inv_pos.mpr (word_pos u)
      rank f := (compat f _ rfl).1
      rat_iff := (compat _ _ rfl).2.1
      height hf := ((compat _ _ rfl).2.2.1 hf).1
      depth p _ hf := ((compat _ _ rfl).2.2.1 hf).2.1 p
      tr z _ hf := ((compat _ _ rfl).2.2.1 hf).2.2 z
      tan hf := ((compat _ _ rfl).2.2.2 _ hf).1
      q t _ hf := ((compat _ _ rfl).2.2.2 _ hf).2 t }
