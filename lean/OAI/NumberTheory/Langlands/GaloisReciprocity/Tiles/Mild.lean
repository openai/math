module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Mild flags

A family of flags is mild if (besides having moderate norm)
it admits approximants to negligible error in any superpolynomial
range.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

variable [Scope] [Clock]

/-- Superpolynomial range. -/
structure Wide (r : ∀ [Tick], ℝ) : Prop where
  pos : 0 < glim r
  gap : PowerGap base (glim r)

variable {r : ∀ [Tick], ℝ}

lemma Wide.invNegl (h : Wide r) : Negligible base (glim r)⁻¹ :=
  (negligible_inv h.pos.ne').mpr h.gap.not_moderate

lemma Wide.top (h : Wide r) {x : HR} (hx : Moderate base x) : x ≤ glim r := by
  by_contra! e
  exact h.gap.not_moderate (hx.of_le h.pos.le e.le)

lemma Wide.div (h : Wide r) {d : ∀ [Tick], ℝ}
    (hd : 0 < glim d) (m : Moderate base (glim d)) : Wide (r/d) where
  pos := by pulse [h.pos, hd] with e a; exact div_pos e a
  gap := by
    have : glim r = glim (r/d) * glim d := by
      pulse [hd] with e; rw [div_mul_cancel₀ _ e.ne']
    exact not_moderate.mp fun hr => h.gap.not_moderate (this ▸ hr.mul m)

lemma Wide.half (h : Wide r) : Wide (r/2) :=
  h.div (by pulse; norm_num) (limited_std _).moderate

variable {A B : ∀ [Tick], Alphabet} {R : ∀ [Tick], Rack}

/-- Tame and hazy to a narrower range. -/
structure Mild (x : ∀ [Tick], R.Flag A) : Prop where
  tame : Tame x
  approx {r : ∀ [Tick], ℝ} : Wide r → ∃ y : ∀ [Tick], R.Flag A, Hazy x y ∧ Often (y.InRange (-r) r)

variable {x y : ∀ [Tick], R.Flag A}

lemma Mild.congr (h : Mild x) (e : Hazy x y) : Mild y where
  tame := e.symm.tame h.tame
  approx hr := by
    obtain ⟨z,hz,a⟩ := h.approx hr
    exact ⟨z,e.symm.trans hz,a⟩

lemma Hazy.clip (e : Hazy x y) (a b : ∀ [Tick], ℝ) :
    Hazy (x.clip a b) (y.clip a b) := by
  refine le_antisymm ((ink_le ?_).trans e.le) (gap_nonneg _ _)
  pulse; exact Score2.dist_clip_clip_le ..

lemma Mild.clip (h : Mild x) (hr : Wide r) : Hazy x (x.clip (-r) r) := by
  obtain ⟨z,e,a⟩ := h.approx hr
  refine e.trans ((hazy_of_eq ?_).trans (e.symm.clip _ _))
  pulse [a] with hz; exact (Score2.toScore_injective hz.clip_eq).symm

lemma Mild.add (h : Mild x) (g : Mild y) : Mild (x+y) where
  tame := h.tame.plus g.tame
  approx {r} hr := by
    obtain ⟨u,e,a⟩ := h.approx hr.half
    obtain ⟨v,f,b⟩ := g.approx hr.half
    refine ⟨u+v,e.plus f,?_⟩
    pulse [a,b] with hu hv
    exact (hu.add hv).mono (by linarith) (by linarith)

lemma Mild.scale (h : Mild x) {c : ∀ [Tick], ℝ}
    (hc : 0 ≤ glim c) (m : Moderate base (glim c)) : Mild (x.scale c) where
  tame := h.tame.scale hc m
  approx {r} hr := by
    have hr' : Wide (r/(c+1)) := by
      apply hr.div
      · pulse [hc] with e; positivity
      · have : glim (c+1) = glim c + 1 := by pulse; rfl
        rw [this]; exact m.add moderate_one
    obtain ⟨z,e,a⟩ := h.approx hr'
    refine ⟨z.scale c,e.scale hc m,?_⟩
    pulse [a,hc,hr.pos] with hz hc hp
    have : c * (r/(c+1)) ≤ r := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    exact (hz.scale hc).mono (by linarith) this

lemma Mild.run (h : Mild x) (p : ∀ [Tick], Port A B) : Mild (R.run p x) where
  tame := h.tame.run p
  approx hr := by
    obtain ⟨z,e,a⟩ := h.approx hr
    refine ⟨_,e.run p,?_⟩
    pulse [a] with hz; exact R.run_inRange p hz

variable {S : ∀ [Tick], Static}
lemma Mild.play {X : ∀ [Tick], Screen S} {x : ∀ [Tick], S.Flag A} (h : Mild x)
    (hrank : Often (X.rank = 1)) : Mild (X.play x) where
  tame := h.tame.play hrank
  approx hr := by
    obtain ⟨z,e,a⟩ := h.approx hr
    refine ⟨_,e.play hrank,?_⟩
    pulse [a] with hz; exact X.play_inRange hz

section
variable {K : ∀ [Tick], Sky} {F : ∀ [Tick], Surface K S}
    {X : ∀ [Tick], Shape K} (p : ∀ [Tick], Pixel X)
    (law : Often F.SlotLaw)
    {x y : ∀ [Tick], p.pane → S.Flag A}

include law

lemma Tame.paint (h : ∀ i : ∀ [Tick], p.pane, Tame (x i)) :
    Tame (p.paint F x) := by
  have : ∃ j : ∀ [Tick], p.pane, Often (∀ i, dist (x i) 0 ≤ dist (x j) 0) := by
    refine Often.choose (p := fun j : p.pane => ∀ i, dist (x i) 0 ≤ dist (x j) 0) ?_
    pulse
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => dist (x i) 0)
      Finset.univ_nonempty
    exact ⟨j,fun i => hj i (Finset.mem_univ _)⟩
  obtain ⟨j,hj⟩ := this
  exact (h j).self.of_le (gap_nonneg ..) (ink_le (by
    pulse [law,hj] with f g; exact p.norm_paint_le f g))

lemma Hazy.paint (h : ∀ i : ∀ [Tick], p.pane, Hazy (x i) (y i)) :
    Hazy (p.paint F x) (p.paint F y) := by
  obtain ⟨c,hc,h⟩ := ink_uniform (cap := 0)
    (f := fun i => dist (x i) (y i)) fun i => ink_zero.symm ▸ (h i).le
  rw [ink_zero] at hc
  exact le_antisymm ((ink_le (by
    pulse [law,h] with f g; exact p.dist_paint_le f g)).trans hc) (gap_nonneg ..)

lemma Mild.paint (h : ∀ i : ∀ [Tick], p.pane, Mild (x i)) :
    Mild (p.paint F x) where
  tame := Tame.paint p law (fun i => (h i).tame)
  approx {r} hr := by
    refine ⟨p.paint F (fun i => (x i).clip (-r) r),
      Hazy.paint p law (fun i => (h i).clip hr),?_⟩
    pulse [law,hr.pos] with f hp
    exact p.paint_range f (fun i => Score.inRange_clip _ (by linarith))

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
