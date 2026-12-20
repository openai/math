/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Horizontal

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

open RateGrid
open scoped Tally

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {s : Slot}

namespace RadialView
variable {X Y : C.Obj}

namespace On
variable {P : RadialView X} {Q : RadialView Y} {U V : X.Sub}
variable {a b x y : ℝˢ}

theorem range_mono (p : P.On a b) (e : x ≤ y) : (P x).range ≤ (P y).range := by
  rintro s z hz
  obtain ⟨u,rfl⟩ := Hom.mem_range.mp hz
  rw [(p.proj _).mem_range,p.comp_apply,min_eq_right e]

theorem ker_anti (p : P.On a b) (e : x ≤ y) : (P y).ker ≤ (P x).ker := by
  rintro s z hz
  rw [Hom.mem_ker] at *
  simpa [hz,min_eq_left e] using (p.comp_apply x y z).symm

theorem hl'_lower (p : P.On s.a s.b) (hs : s.InRange G)
    (ax : s.a ≤ x) (xb : x ≤ s.b) (hu : U ≤ (P x).range) :
    G.res x⁻¹ * U.dim ≤ P.hl' s U := by
  have lp : Legal P := p.legal
  rw [← hs.avg_fraction ax]
  unfold hl'; focus_sum
  intro i
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  rcases le_total (l i) (s.a/x) with hi | hi
  · rw [inf_eq_left.mpr (hu.trans (p.range_mono (Slot.fcut_of_le ax xb hi)))]
    cash [U.dim_nonneg, fraction_bounds (s.a/x) i]
  · rw [fraction_zero hi,zero_mul]
    exact Obj.Sub.dim_nonneg _

theorem hl_lag (p : P.On s.a s.b) (U : X.Sub) :
    P.hl s U = s.hrate G * avg G (fun i => ((P (s.fcut (r i))).image U).dim)
      + s.hrate G * (N G)⁻¹ * U.dim := by
  have lp : Legal P := p.legal
  have one : (Hom.id X).image U = U := by ext; simp [hx_mem]
  have zero : (0 : X ⟶ₕ X).image U = ⊥ := by
    apply bot_unique; rw [Hom.image_le]
    intro s x _
    simp
  rw [hl, lag (fun t => ((P (s.fcut t)).image U).dim), s.fcut_zero,s.fcut_one,
    p.left,p.right,one,zero,Obj.Sub.dim_bot]
  ring

theorem hl'_lag (p : P.On s.a s.b) (U : X.Sub) :
    P.hl' s U = s.hrate G * avg G (fun i => (U ⊓ (P (s.fcut (r i))).range).dim)
      + s.hrate G * (N G)⁻¹ * U.dim := by
  have lp : Legal P := p.legal
  have one : (Hom.id X).range = ⊤ := by ext; simp [hx_mem]
  have zero : (0 : X ⟶ₕ X).range = ⊥ := by ext; simp [hx_mem,eq_comm]
  rw [hl', lag (fun t => (U ⊓ (P (s.fcut t)).range).dim), s.fcut_zero,s.fcut_one,
    p.left,p.right,one,zero,inf_top_eq,inf_bot_eq, Obj.Sub.dim_bot]
  ring

theorem hl_upper (p : P.On s.a s.b) (hs : s.InRange G)
    (ax : s.a ≤ x) (hu : U ≤ (P x).ker) :
    P.hl s U ≤ G.res x⁻¹ * U.dim + s.hrate G * (N G)⁻¹ * U.dim := by
  have lp : Legal P := p.legal
  rw [p.hl_lag, ← hs.avg_fraction ax, add_le_add_iff_right]
  focus_sum
  intro i
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  rcases le_total (r i) (s.a/x) with hi | hi
  · rw [fraction_one hi, one_mul]; exact Hom.dim_image_le ..
  · have e : (P (s.fcut (r i))).image U ≤ ⊥ := by
      rw [Hom.image_le,Hom.preimage_bot]
      exact hu.trans (p.ker_anti (Slot.fcut_of_ge ax hi))
    rw [bot_unique e, Obj.Sub.dim_bot]
    exact mul_nonneg (fraction_bounds _ _).1 U.dim_nonneg

theorem hl_slice (p : P.On s.a s.b) (hs : s.InRange G) (c : s.Cell x y)
    (hu : U ≤ (P.slice x y).range) :
    G.res y⁻¹ * U.dim ≤ P.hl' s U ∧
    P.hl s U ≤ G.res x⁻¹ * U.dim + s.hrate G * (N G)⁻¹ * U.dim := by
  rw [p.range_slice c.2.1] at hu
  exact ⟨p.hl'_lower hs (c.1.trans c.2.1) c.2.2 (hu.trans inf_le_right),
    p.hl_upper hs c.1 (hu.trans inf_le_left)⟩

theorem hl_phases (p : P.On s.a s.b) {f : X ⟶ₕ X} (h : f.Projector)
    (comm : ∀ t, (P t).comp f = f.comp (P t)) (U V : X.Sub) :
    P.hl s (f.image U ⊔ (Hom.id X - f).image V) =
      P.hl s (f.image U) + P.hl s ((Hom.id X - f).image V) := by
  have comm' (t) : (P t).comp (Hom.id X - f) = (Hom.id X - f).comp (P t) := by
    ext z
    have e := Hom.congr (comm t) z
    rw [Hom.comp_apply,Hom.comp_apply] at e
    simp [e]
  have lp : Legal P := p.legal
  unfold hl; focus_sum
  intro
  rw [Hom.image_sup,← Hom.image_comp,comm,Hom.image_comp,
    ← Hom.image_comp _ _ V,comm', Hom.image_comp,
    ← mul_add,← Obj.Sub.dim_inf_add_sup, h.inf_compl,
    Obj.Sub.dim_bot,zero_add]

/-- The gain in horizontal length on splitting is comparable to radial leakage. -/
theorem hl_gain (p : P.On s.a s.b) (hs : s.InRange G)
    {f : X ⟶ₕ X} (h : f.Projector)
    (comm : ∀ t, (P t).comp f = f.comp (P t)) (U : X.Sub) :
    G.res s.b⁻¹ * (f.image U).leak U ≤
      P.hl s (f.image U) + P.hl s ((Hom.id X - f).image U) - P.hl s U ∧
    P.hl s (f.image U) + P.hl s ((Hom.id X - f).image U) - P.hl s U ≤
      G.res s.a⁻¹ * (f.image U).leak U := by
  rw [← p.hl_phases h comm,h.leak,← Obj.Sub.dim_inf_add_sup,h.inf_compl,
    Obj.Sub.dim_bot,zero_add]
  exact ⟨p.hl_slope_lower hs (h.le_sup_compl U),p.hl_slope_upper hs (h.le_sup_compl U)⟩

theorem hl_slice_le_add (p : P.On s.a s.b) (U : X.Sub)
    {m : ℝˢ} (xm : x ≤ m) (my : m ≤ y) :
    P.hl s ((P.slice x y).image U) ≤
      P.hl s ((P.slice x m).image U) + P.hl s ((P.slice m y).image U) := by
  rw [← p.split_left xm my,← p.split_right xm my,Hom.image_comp,Hom.image_comp,
    ← p.hl_phases (p.proj _) (fun _ => p.comm _ _)]
  exact p.hl_mono ((p.proj _).le_sup_compl _)

end On
end RadialView
end OAI.NumberTheory.RankCircuits.Square
