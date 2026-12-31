module

public import OAI.NumberTheory.Langlands.LocalSB

/-! # SB functions on totally disconnected groups -/

public section

namespace OAI.NumberTheory.Langlands.IsLocalSB

open Langlands


variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [TopologicalSpace G]
  [TopologicalSpace H] {f g : G → ℂ}

theorem indicator_lc [T2Space G] {s : Set G} (ho : IsOpen s) (hc : IsCompact s)
    (hf : IsLocallyConstant f) : IsLocalSB (s.indicator f) := by
  have h := (LocallyConstant.indicator ⟨f,hf⟩ ⟨hc.isClosed, ho⟩).isLocallyConstant
  exact .inl ⟨h, .of_support_subset_isCompact hc Set.support_indicator_subset⟩

theorem indicator [T2Space G] {s : Set G} (ho : IsOpen s) (hc : IsCompact s)
    (c : ℂ) : IsLocalSB (s.indicator (fun _ => c)) :=
  indicator_lc ho hc (.const _)

variable [TotallyDisconnectedSpace G]

theorem lc (hf : IsLocalSB f) : IsLocallyConstant f :=
  (isLocalSB_iff_of_totallyDisconnected.mp hf).1

theorem compactSupport (hf : IsLocalSB f) : HasCompactSupport f :=
  (isLocalSB_iff_of_totallyDisconnected.mp hf).2

theorem comp_homeo (hf : IsLocalSB f) (e : H ≃ₜ G) : IsLocalSB (f ∘ e) :=
  .inl ⟨hf.lc.comp_continuous e.continuous, hf.compactSupport.comp_homeomorph e⟩

theorem lc_mul (hf : IsLocalSB f) (hg : IsLocallyConstant g) : IsLocalSB (g * f) :=
  .inl ⟨hg.mul hf.lc, hf.compactSupport.mul_left⟩

theorem mul_lc (hf : IsLocalSB f) (hg : IsLocallyConstant g) : IsLocalSB (f * g) :=
  mul_comm g f ▸ hf.lc_mul hg


open Filter Topology

theorem _root_.OAI.NumberTheory.Langlands.IsLocallyConstant.eventually_eq_on_compact {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X × Y → Z}
    (hf : IsLocallyConstant f) {s : Set Y} (hc : IsCompact s) (x : X) :
    ∀ᶠ w in 𝓝 x, ∀ y ∈ s, f (w,y) = f (x,y) := by
  have ho : IsOpen {p | f p = f (x,p.2)} :=
    hf.prodMk (hf.comp_continuous (continuous_const.prodMk continuous_snd)) {p | p.1 = p.2}
  obtain ⟨_,_,hu,-,hx,hs,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hc ho (by rintro ⟨w,y⟩ ⟨hw,_⟩; cases hw; exact Eq.refl _)
  filter_upwards [hu.mem_nhds (hx rfl)] with w hw y hy
  exact h (a := (w,y)) ⟨hw,hs hy⟩


omit [AddCommGroup H] in
/-- Family of pullbacks by continuous maps with continuous family of left inverses. -/
theorem lc_family (hf : IsLocalSB f) {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {a : X → H → G} (ca : Continuous (Function.uncurry a))
    {b : X → G → H} (cb : Continuous (Function.uncurry b))
    (h : ∀ x y, b x (a x y) = y) :
    IsLocallyConstant (fun x => f ∘ a x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨s,sc,sx⟩ := exists_compact_mem_nhds x
  let t := Function.uncurry b '' (s ×ˢ tsupport f)
  have tc : IsCompact t := (sc.prod hf.compactSupport).image cb
  filter_upwards [sx, (hf.lc.comp_continuous ca).eventually_eq_on_compact tc x] with w hw he
  funext y
  by_cases hy : y ∈ t
  · exact he _ hy
  have zero {u} (hu : u ∈ s) : f (a u y) = 0 := by
    by_contra hn
    exact hy ⟨(u,a u y), ⟨hu, subset_tsupport _ hn⟩, h u y⟩
  exact (zero hw).trans (zero (mem_of_mem_nhds sx)).symm


theorem add_ultra (hf : IsLocalSB f) (hg : IsLocalSB g) : IsLocalSB (f + g) :=
  .inl ⟨hf.lc.add hg.lc, hf.compactSupport.add hg.compactSupport⟩

theorem sub_ultra (hf : IsLocalSB f) (hg : IsLocalSB g) : IsLocalSB (f - g) :=
  .inl ⟨hf.lc.sub hg.lc, hf.compactSupport.sub hg.compactSupport⟩

theorem smul_ultra (hf : IsLocalSB f) (c : ℂ) : IsLocalSB (c • f) :=
  hf.lc_mul (.const c)

end OAI.NumberTheory.Langlands.IsLocalSB
