/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Bow
public import OAI.NumberTheory.RankCircuits.Lens.Radial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section
open HX
variable {G : Scale} {σ : Sig G} {C : HX G σ} {X : C.Obj}

lemma RadialView.On.dim_slice {P : RadialView X} {a b l r} (p : P.On a b) (e : l ≤ r) :
    (P.slice l r).range.dim = (P r).range.dim - (P l).range.dim := by
  rw [p.range_slice e, inf_comm,eq_sub_iff_add_eq]
  have im : (P l).image (P r).range = (P l).range := by
    rw [Hom.range,← Hom.image_comp,p.comp,min_eq_left e]
    rfl
  simpa only [im] using (P l).dim_inf_ker_add_image (P r).range

lemma carve {p q : X ⟶ₕ X} (h : q.Projector)
    (l : p.comp q = q) (r : q.comp p = q) (d : p.range.dim = q.range.dim) : p = q := by
  have i : q.range = p.range :=
    Obj.Sub.eq_of_le_of_dim_ge (by nth_rw 1 [← l]; rw [Hom.range,Hom.image_comp]; exact p.image_le_range _)
      d.le
  ext u
  calc
    _ = q (p u) := (h.mem_range.mp (i.symm ▸ p.apply_mem_range u)).symm
    _ = q u := by simpa using Hom.congr r u

lemma carve_id {q : X ⟶ₕ X} (h : q.Projector) (d : q.range.dim = X.dim) :
    q = Hom.id X :=
  (carve h (p := Hom.id X) (by ext; simp) (by ext; simp) (by
    have i : (Hom.id X).range = ⊤ := by ext; simp [Hom.mem_range]
    rw [d,i,Obj.Sub.dim_top])).symm

end

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

/-- Criterion for regular radial splitting:
modeled interval; arc projection semantics;
uniform density on band; matching total dimension. -/
structure Rainbow (X : z.Stage) (K L : z.soil p) (P : ℝˢ → RadialView X.obj)
    (d a b : ℝˢ) : Prop where
  model : Model X K L
  legal : Legal (P a)
  sign (l r) : Paints X X (P l r) K (z.bow l r)
  pos : 0 < a
  le : a ≤ b
  cap : b ≤ a*p.num
  md : z.G.Mod d
  density : ∀ c ∈ z.fog a b, z.density K L c =ₐ[z.G.v] d
  total : (X.obj.dim / z.unit).val =ₐ[z.G.v] d * hlog (b/a)

namespace Rainbow
variable {z} {X : z.Stage} {K L : z.soil p} {P : ℝˢ → RadialView X.obj}
  {a b d l r : ℝˢ} (h : z.Rainbow X K L P d a b)
include h

lemma dim (x : a ≤ l) (y : l ≤ r) (w : r ≤ b) :
    ((P l r).range.dim / z.unit).val =ₐ[z.G.v] d * hlog (r/l) :=
  (h.sign ..).bow_dim h.model (h.pos.trans_le x) y
    ((w.trans h.cap).trans (mul_le_mul_of_nonneg_right x (by trop))) h.md
    (fun c hc => h.density c (z.fog_mono x w hc))

lemma on : (P a).On a b where
  legal := h.legal
  comp _ _ := ((h.sign ..).bow_comp (h.sign ..)).eq_same (h.sign ..) h.model.fits (z.bow_min ..)
  left := (h.sign ..).bow_zero h.model.fits
  right := carve_id ((h.sign ..).bow_proj h.model.fits)
    ((div_left_inj' z.unit_pos.ne').mp (Scale.R.eq_iff.mpr ((h.dim le_rfl h.le le_rfl).trans h.total.symm)))

lemma slice (x : a ≤ l) (y : l ≤ r) (w : r ≤ b) :
    (P a).slice l r = P l r := by
  have plus := z.bow_mono (p := p) x (show r ≤ r from le_rfl)
  have neg := z.bow_sep h.pos x (w.trans h.cap)
  have s := (h.sign a r).sub (h.sign a l) h.model.fits
  apply carve ((h.sign ..).bow_proj h.model.fits)
  · refine (s.comp (h.sign ..) ((z.bow_sends ..).sub (z.bow_sends ..))).eq_same
      (h.sign ..) h.model.fits ?_
    refine Rod.ext (fun c u => ?_)
    simp only [Rod.mul_hit,Rod.sub_hit]
    rw [←Rod.mul_hit,←Rod.mul_hit,plus,neg,Rod.zero_hit,sub_zero]
  · refine ((h.sign ..).bow_comp s).eq_same (h.sign ..) h.model.fits ?_
    rw [z.bow_comm]
    refine Rod.ext (fun c u => ?_)
    simp only [Rod.mul_hit,Rod.sub_hit]
    rw [←Rod.mul_hit,←Rod.mul_hit,plus,neg,Rod.zero_hit,sub_zero]

  · rw [h.on.dim_slice y,← div_left_inj' z.unit_pos.ne',sub_div,Scale.R.eq_iff,Scale.R.val_sub]
    have g : hlog (r/a) - hlog (l/a) = hlog (r/l) := by
      have := h.pos
      standardize with this x y
      rw [Real.log_div,Real.log_div,Real.log_div]
      · abel
      all_goals linarith
    have k := h.dim x y w
    rw [←g,mul_sub] at k
    trop [h.dim le_rfl (x.trans y) w,h.dim le_rfl x (y.trans w)]

end Rainbow

end Boat
end OAI.NumberTheory.RankCircuits.Square
