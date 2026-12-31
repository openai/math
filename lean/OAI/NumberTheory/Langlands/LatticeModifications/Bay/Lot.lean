module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

/-!
# Badge patch, with a margin

Given palette width x, the peak volume is the patch volume. To
accommodate a solid piece of slightly less than this width we also
apply to widths scaled down a little. Volume is continuous and we
still have the aperture condition, since the rotation has a strict
margin on its hub.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Worth Supply
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}

open Classical in
def lot (t : Terrain l y) (s : Spire l) (u : S.clock.Color)
    {f : Face} (x : f → ℝ) : Link.Patch l where
  base := s.x
  arm := s.y
  q := s.q
  face := f
  color := t.sched.color
  width a := if h : a ∈ f then x ⟨a,h⟩ else 0
  hub := u
  w := s.w

variable {t : Terrain l y} {s : Spire l} {f : Face} {u : S.clock.Color} {x : f → ℝ}

lemma lot_width {a} (ha : a ∈ f) :
    (lot t s u x).width a = x ⟨a,ha⟩ := dite_eq_left ha

lemma lot_hub (z) : (lot t s u x).hubWidth z = supply t u x z := by
  unfold Link.Patch.hubWidth supply
  rw [show (lot t s u x).face = f from rfl, ← Finset.sum_attach]
  refine Finset.sum_congr Finset.attach_eq_univ ?_
  intro a _
  rw [lot_width a.prop]
  rfl

lemma lot_polar : (lot t s u x).polar = S.clock.bleed (t.sched.paint f x) := by
  unfold Schedule.paint
  rw [ClockData.bleed_tint]
  ext i
  unfold Link.Patch.polar
  change _ = ∑ a : f, x a * S.clock.len (t.sched.color a) i
  rw [show (lot t s u x).face = f from rfl, ← Finset.sum_attach]
  refine Finset.sum_congr Finset.attach_eq_univ ?_
  intro a _
  rw [lot_width a.prop]
  rfl

variable {Ω : Worth.Mask S} {e : Eagle s Ω}
  {paint : ((f → ℝ) × ℝ) →ₗ[ℝ] S.clock.PeakWidth}

lemma lot_volume (h : Turn t f e paint) (j : ℝ) :
    (lot t s u x).volume j = e.O.gross (paint (x,j)) := by
  have vol : _ = _ := h.valid.usable.gross (paint (x,j))
  refine Eq.trans ?_ vol.symm
  unfold ClockData.PeakWidth.raw Link.Patch.volume
  rw [lot_polar, h.ap, h.total]
  rfl

lemma lot_rational (h : e.Valid) :
    (lot t s u x).Rational := by
  intro i
  obtain ⟨i,rfl⟩ := (s.q.arr false).panelEquiv.surjective i
  refine ⟨(e.fan.vec () ((s.q.arr false).profile.outIdx i) : ℕ) / (e.fan.W : ℕ), ?_⟩
  change _ = s.w _
  rw [← (s.q.arr false).boxSpeed_out p s.w i, ← h.air.speed]
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

lemma stays_eq (hs : s.Stays t.venue) {z} (hz : z ∈ s.slots) :
    t.venue.quake z = s.q := by
  simp [Spire.slots] at hz
  rcases hz with rfl | rfl
  · exact hs.x
  · exact hs.y

lemma stays_shape (hs : s.Stays t.venue) {z} (hz : z ∈ s.slots) :
    y z = s.q.shape :=
  congrArg FieldSetup.Scope.Quake.shape (stays_eq hs hz)

lemma lot_fit {G : Face} (h : Turn t f e paint) (leg : Terrain.Legal G t)
    (sub : f ⊆ G) (slots : f.slots = s.slots) (stays : s.Stays t.venue)
    (sp : S.clock.Spans p (s.q.shape.order false) u s.w) (hx : 0 ≤ x)
    (ap : 0 < (lot t s u x).aperture) :
    (lot t s u x).Fit := by
  have hs := h.valid.air.sane
  have root : s.x ∈ G.slots := Face.slots_mono sub (by simp [slots, Spire.slots])
  have slot a (ha : a ∈ f) : a.1 ∈ s.slots := by
    rw [←slots]; exact Finset.mem_image_of_mem _ ha
  refine {
    panels := h.panels
    positive := h.positive
    ne := hs.diff
    legal := show s.q.Legal from stays.x ▸ leg.legal _ root
    ordinary := hs.ordinary
    standard := show s.q.Standard from stays.x ▸ leg.standard _ root
    slot := slot
    nonneg := fun a (ha : a ∈ f) => by rw [lot_width ha]; exact hx _
    strict := ?_
    spread := fun a ha => (leg.chamber a (sub ha)).2
    hub := ?_
    span := sp
  }
  · intro a ha
    have g := (leg.chamber a (sub ha)).1
    rw [stays_shape stays (slot a ha)] at g
    change S.clock.Strict _ _
    cases b : t.side a <;> rw [b] at g
    · exact g
    · rw [← hs.ordinary] at g
      exact g
  · intro z (hz : z ∈ s.slots)
    unfold Link.Patch.aperture at ap
    rw [lot_hub, lot_hub] at ap
    have hp z : 0 ≤ supply t u x z :=
      Finset.sum_nonneg fun a _ => by split <;> [exact hx _; exact le_rfl]
    have hm : 0 < min (supply t u x s.x) (supply t u x s.y) :=
      lt_of_le_of_ne (le_min (hp _) (hp _))
        (Ne.symm (right_ne_zero_of_mul ap.ne'))
    rw [lot_hub]
    simp [Spire.slots] at hz
    rcases hz with rfl | rfl
    · exact (lt_min_iff.mp hm).1
    · exact (lt_min_iff.mp hm).2

lemma continuous_aperture : Continuous fun x : f → ℝ => (lot t s u x).aperture := by
  simp only [Link.Patch.aperture, lot_hub]
  have hc z : Continuous fun x : f → ℝ => supply t u x z := by
    unfold supply
    refine continuous_finsetSum _ fun _ _ => ?_
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  exact (continuous_const (y := S.clock.fuel u s.w)).mul ((hc s.x).min (hc s.y))

lemma margin {G : Face} (h : Turn t f e paint) (leg : Terrain.Legal G t)
    (sub : f ⊆ G) (slots : f.slots = s.slots) (stays : s.Stays t.venue)
    {j ε : ℝ} (hx : 0 ≤ x) (hj : 0 < j) (hw : e.O.wide (paint (x,j))) (he : 0 < ε) :
    ∃ (u : S.clock.Color) (δ : ℝ), 0 < δ ∧ δ < 1 ∧
      let L := lot t s u ((1-δ) • x)
      L.Fit ∧ j < L.aperture ∧ e.O.gross (paint (x,j)) - ε < L.volume j := by
  obtain ⟨u,hsp,hub⟩ := h.hub
  have ht : Tendsto (fun δ : ℝ => (1-δ) • x) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds) |>.smul
       (tendsto_const_nhds (x := x)))
  have hap : j < (lot t s u x).aperture := by
    rw [Link.Patch.aperture, lot_hub, lot_hub]
    exact hub x j hx hj hw
  have hg : Continuous e.O.gross := h.valid.usable.sound.gross_continuous
  have hc : Continuous (fun x => e.O.gross (paint (x,j))) :=
    hg.comp (paint.continuous_of_finiteDimensional.comp (continuous_id.prodMk continuous_const))
  obtain ⟨δ,ha,hv,hδ,hδ'⟩ := (Eventually.and
    (((continuous_aperture.tendsto x).comp ht).eventually (lt_mem_nhds hap))
    (Eventually.and (((hc.tendsto x).comp ht).eventually (lt_mem_nhds (sub_lt_self _ he)))
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)))).exists
  refine ⟨u,δ,hδ,hδ', lot_fit h leg sub slots stays hsp
    (smul_nonneg (sub_nonneg.mpr hδ'.le) hx) (hj.trans ha), ha, ?_⟩
  rw [lot_volume h]
  exact hv

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
