module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Reading
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Read

/-! First-coefficient enclosure for m-readings. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

abbrev mark (C) := d.cell d.w C

def first (B C U) := (d.mark B U).tensor (d.seat C)
def second (B C F) := (d.seat B).tensor (d.mark C F)

def Encloses (F G : Set d.M) (U : Set ℂ) : Prop :=
  closure ((fun p : d.M × d.M => d.K p.1 p.2) '' (F ×ˢ G)) ⊆ U

def around (m) (U : Set ℂ) := (fun x => d.K x m) ⁻¹' U

theorem around_meas (m) {U} (u : MeasurableSet U) : MeasurableSet (d.around m U) :=
  (d.v.continuousK.comp (continuous_id.prodMk continuous_const)).measurable u

variable {d} {B C : Box d.L} {F G : Set d.M} {U : Set ℂ}

theorem Encloses.safe (e : d.Encloses F G U) (u : IsOpen U) (m : d.M) :
    ∀ᶠ K in d.zoom m,
      ∀ p ∈ K, ∀ x y z, y ∈ F → z ∈ G → d.K x p = d.K y z → x ∈ d.around m U := by
  let H := closure ((fun p : d.M × d.M => d.K p.1 p.2) '' (F ×ˢ G))
  let bad := (fun p : d.M × d.M => d.K p.1 p.2) ⁻¹' H ∩
    Prod.fst ⁻¹' (d.around m U)ᶜ
  have a : IsOpen (d.around m U) := u.preimage (d.v.continuousK.comp
    (continuous_id.prodMk continuous_const))
  have b : IsClosed bad := (isClosed_closure.preimage d.v.continuousK).inter
    (a.isClosed_compl.preimage continuous_fst)
  have n : (Prod.snd '' bad)ᶜ ∈ 𝓝 m := by
    apply (b.isCompact.image continuous_snd).isClosed.isOpen_compl.mem_nhds
    rintro ⟨⟨x,p⟩,⟨h,hn⟩,rfl⟩
    exact hn (e h)
  filter_upwards [d.zoom_small m n] with K sub p hp x y z hy hz eq
  by_contra neg
  exact sub hp ⟨(x,p),⟨subset_closure ⟨(y,z),⟨hy,hz⟩,eq.symm⟩,neg⟩,rfl⟩

variable (d)

def markPanel (B C : Box d.L) (F : Set d.M) : d.Panel B d.stock :=
  (d.deep B).showPanel d.stock (fun _ => d.mark C F)

theorem panel_fst (h : d.g.Near B C) (hf : MeasurableSet F) :
    ∀ᶠ t in d.samples B, d.markPanel B C F t =
      (d.lens B C t).cell (Prod.fst ⁻¹' F) := by
  filter_upwards [d.reads_near h] with t g
  rw [← PMeter.cell_fst _ hf,(d.valid _).lensPair_fst g,
    (d.valid _).markAt_cell g.mem g.src g.pos]
  rfl

theorem panel_inter (h : d.g.Near B C) (hf : MeasurableSet F) (hg : MeasurableSet G) :
    ∀ᶠ t in d.samples B, (d.markPanel B C F ⊓ d.glowPanel B C G) t =
      (d.lens B C t).cell (F ×ˢ G) := by
  filter_upwards [d.panel_fst h hf,d.glowPanel_lens h hg] with t a b
  rw [Pi.inf_apply,a,b,← PMeter.cell_inter _ (measurable_fst hf) (measurable_snd hg)]
  rfl

variable [WindowUp] [Weave]
variable (m : d.M)

private theorem loss_first (h : d.g.Near B C) (hf : MeasurableSet F) (hg : MeasurableSet G)
    (u : IsOpen U) (enc : d.Encloses F G U) :
    d.loss m B d.w d.stock (d.first B C (d.around m U))
      ((d.deep B).hit (d.markPanel B C F ⊓ d.glowPanel B C G)) = 0 := by
  apply d.loss_zero
  filter_upwards [enc.safe u m,d.zoom_basic m] with K k basic
  filter_upwards [d.samples_reads (d.fit h),d.reads_near h,d.panel_inter h hf hg] with t b c i
  rw [patch,first,Site.sp_tensor,i]
  apply le_inf
  · apply Site.rect_cond_left
    intro e
    by_cases ex : ∃ y ∈ F, ∃ z ∈ G, d.K y z = d.c.ρ _ e
    · right
      apply (d.site B t).gap_cell b basic.1 (d.around_meas m u.measurableSet)
      apply d.v.len_rect_zero b e (measurableSet_singleton _) (d.v.minus _ e) basic.1
        (d.around_meas m u.measurableSet).compl
      obtain ⟨y,hy,z,hz,w⟩ := ex
      intro p hp x hx (eq : d.K p x = _)
      apply hx
      apply k p hp x y z hy hz
      have s : conj (d.K p x) = d.K x p := inner_conj_symm ..
      rw [← s,eq,starRingEnd_self_apply,w]
    left
    exact d.v.len_cell_zero c e (measurableSet_singleton _) (d.v.plus _ e) (hf.prod hg)
      fun y z h w => ex ⟨y,h.1,z,h.2,w⟩
  · refine inf_le_right.trans (((d.site B t).right ..).monotone ?_)
    exact ((d.lens B C t).cell_le _).trans_eq ((d.valid _).lensPair_carrier c)

variable [d.Visible] [d.Stable]

/-- Incoming marker cell splits along the reading partition. -/
theorem knot_split (h : d.g.Near B C) (hf : MeasurableSet F) (hg : MeasurableSet G) :
    (d.second B C F ⊓ (d.reading m B C).cell G) ⊔
    (d.second B C F ⊓ (d.reading m B C).cell Gᶜ) = d.second B C F := by
  have foc := d.focus_pair m h
  have second : Match (d.loss m B d.w d.stock) (d.second B C F)
      ((d.deep B).hit (d.markPanel B C F)) := d.match_fixed _ _ _ _ (d.fit h) _
  apply (foc.match_eq
    (foc.match_sup (foc.match_inf second (d.reading_match m h hg))
      (foc.match_inf second (d.reading_match m h hg.compl))) second).mpr
  rw [glow,glow, ← Page.hit_inf, ← Page.hit_inf, ← Page.hit_sup]
  apply Page.hit_eq_hit
  change ∀ᶠ t in d.samples B, _
  filter_upwards [d.panel_fst h hf,d.panel_inter h hf hg,d.panel_inter h hf hg.compl] with t a b c
  rw [Pi.sup_apply,b,c,a, ← PMeter.cell_union _ (hf.prod hg) (hf.prod hg.compl)]
  congr 1
  ext ⟨x,y⟩; simp; tauto

/-- Kernel enclosure. -/
theorem knot (h : d.g.Near B C) (hf : MeasurableSet F) (hg : MeasurableSet G)
    (u : IsOpen U) (enc : d.Encloses F G U) :
    d.second B C F ⊓ (d.reading m B C).cell G ≤ d.first B C (d.around m U) := by
  have foc := d.focus_pair m h
  have both : Match (d.loss m B d.w d.stock)
      (d.second B C F ⊓ (d.reading m B C).cell G)
      ((d.deep B).hit (d.markPanel B C F ⊓ d.glowPanel B C G)) := by
    rw [Page.hit_inf]
    exact foc.match_inf (d.match_fixed _ _ _ _ (d.fit h) _) (d.reading_match m h hg)
  exact gap_eq_zero.mp (le_antisymm
    ((foc.gap_match both _).trans_eq (d.loss_first m h hf hg u enc)) (gap_nonneg ..))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
