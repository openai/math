module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lantern.Postulates
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lantern.Reading.Layer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lantern.Sundial

/-! Derive Carousel. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

namespace Lantern

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {S : RankPP Mat} {d : ℝ} {l : Label K C} {W : Wire K ℤ S d} {t : ℤ} {V : ℝ → S.Window}
  {e A : Amp} {I : Finset ℤ} {J : Links C} {F : Palette l} {s : Segment e}


set_option backward.isDefEq.respectTransparency.types false in
private lemma patch_zero :
    patchwork s (⊥ : I → Level A) = 0 := by
  unfold patchwork
  refine Finset.sum_eq_zero (fun i _ => ?_)
  ext z
  simp [strip, Set.indicator, age]
  exact fun _ => rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma cover_eq (W : Wire K ℤ S d) (t) (A : Amp) (g : Rays e I)
    (U : Finset g.Col) :
    cover W t A g.toGrid U = W.scalar (.single t (∑ a, patchwork (g.seg a)
      (if a ∈ U then (⊤ : I → Level A) else ⊥))) := by
  simp only [apply_ite, patch_zero, ← Finset.sum_filter]
  simp [cover, blank, patchwork, g.eq]

set_option backward.isDefEq.respectTransparency.types false in
private lemma eventual_sep (ap : Aperture W t V e A I) (hd : 0 < d)
    (g : Rays e I) (U T : Finset g.Col) (h : Disjoint U T) :
    ∀ᶠ H in atTop, overlap (V H) (cover W t A g.toGrid U) (cover W t A g.toGrid T) = 0 := by
  let x (a) := if a ∈ U then (⊤ : I → Level A) else ⊥
  let y (a) := if a ∈ T then (⊤ : I → Level A) else ⊥
  have inf (a) : (x ⊓ y) a = ⊥ := by
    by_cases ha : a ∈ U
    · simp [x,y,Finset.disjoint_left.mp h ha]
    simp [x,y,ha]
  have c (a) : clash (fun i j : I => charge (g.seg a) i j) (x a) (y a) = 0 := by
    unfold clash x y
    split_ifs <;> simp [dif, A.pos.le]
  filter_upwards [ap _ _ g.disjoint x y] with H hh
  simp only [c, inf, patch_zero, Finset.sum_const_zero, add_zero] at hh
  rw [cover_eq, cover_eq]
  apply (mul_eq_zero.mp (show d * _ = 0 from hh.trans ?_)).resolve_left hd.ne'
  rw [overlap, inf_idem, (V H).len, mul_left_comm, W.scalar_len]
  simp [Finsupp.mass, hd.le]

private lemma sep_down (hd : 0 < d) (r : Reading W t V J F A I s)
    (x y) {H} (hH : 0 ≤ H) (ev : ∀ᶠ h in atTop, overlap (V h) x y = 0) :
    overlap (V H) x y = 0 := by
  obtain ⟨h,hh,e⟩ := ((eventually_ge_atTop H).and ev).exists
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd.ne'
  rw [← r.size hH]
  obtain ⟨g,f,-⟩ := r.lower hH hh
  have l := g.rk (g.meet (f x) (f y))
  rw [add_zero, inf_inf_inf_comm, inf_idem] at l
  apply le_antisymm _ ((r.room H).zero ▸ rk_mono bot_le)
  rw [← l]
  exact (rk_mono inf_le_left).trans (by rw [r.size (hH.trans hh),e,mul_zero])

set_option backward.isDefEq.respectTransparency.types false in
private lemma readable (h : Visible W t V l J e A I)
    (scale : ∀ H, 0 ≤ H → (V H).scale = H) (hd : 0 < d) (b : Light e A I) :
    Readable W t V l J e A I b.long := by
  intro F ε hε
  obtain ⟨δ,hδ,read⟩ := h.2 F
  obtain ⟨c,hc,allow⟩ := W.narrow ⟨_,A.pos.le⟩
  obtain ⟨g,hg⟩ := rays e I (lt_min hδ (lt_min hc hε))
  rw [lt_min_iff, lt_min_iff] at hg
  have get (a) := read (g.seg a) (by rw [g.wid]; exact hg.1)
  refine ⟨_, gauge b F g, hg.2.2, ?_, ?_, ?_⟩
  · intro a i z
    exact allow t _ (g.narrow a i hg.2.1) _ z.property.2
  · intro H hH u v disj
    have : Nonempty g.Col := by
      by_contra! hn
      exact e.pos.ne (by simpa using g.sum)
    obtain ⟨a⟩ := this
    obtain ⟨r⟩ := get a
    exact sep_down hd r _ _ (b.long_pos.le.trans hH) (eventual_sep h.1 hd g u v disj)
  · intro a u ass
    obtain ⟨r⟩ := get a
    refine ⟨r.project u, r.project_ok h.1 scale _ (fun _ _ => rfl)
      (fun i j => rays_ratio g a i j) (fun _ _ => rfl)
      b.pos.le (b.maxc _) (le_max_right _ _) u ass.mono ass.size ?_ ?_,
      fun H hH _ _ => r.size hH _ _, r.link⟩
    · simpa [panel, patchwork, blank, g.eq] using ass.scalar
    · simpa [g.eq] using ass.part

/-- Postulates suffice to invoke `FieldTarget` via Carousel. -/
theorem Postulates.carousel {M : WordKit} {B : Input K ℤ M} {D : Ports C}
    (P : Postulates B l D) : Nonempty (Carousel B l D) := by
  refine ⟨⟨P.window, P.scale, P.pays, ?_⟩⟩
  intro v A I n i hn bound
  obtain ⟨b⟩ := light (D.e v) A I
  refine ⟨b.long,b.long_pos.le,fun t =>
    readable (P.visible v A I n i hn bound t) ?_ (stationSize_pos n) b⟩
  intro H hH
  exact ((P.window t v H).scale_eq _).trans (P.scale t v H hH)

end Lantern
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
