module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Buoys and Swells through sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open scoped Topology

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable {F : Face} {m : S.Records}

variable (π : (W.bind V).Reindex U)

theorem sampleReal {f : I → ℝ} {c : ℝ} (t : Tendsto f U.f (𝓝 c)) :
    ∃ g : J → ℝ, Tendsto g W.f (𝓝 c) ∧
      ∀ᶠ j in W.f, Tendsto (fun k => f (slice π j k)) (V j).f (𝓝 (g j)) := by
  let g j := limUnder (V j).f fun k => f (slice π j k)
  have h : ∀ᶠ j in W.f, Tendsto (fun k => f (slice π j k)) (V j).f (𝓝 (g j)) := by
    filter_upwards [slice_eventually π
      (t.eventually (Icc_mem_nhds (sub_one_lt _) (lt_add_one _)))] with j e
    obtain ⟨_,_,h⟩ := (@isCompact_Icc ℝ _ _ _ (c-1) (c+1)).ultrafilter_le_nhds'
      ((V j).ultra.map (fun k => f (slice π j k))) e
    exact tendsto_nhds_limUnder ⟨_,h⟩
  exact ⟨g,(rows_tendsto_iff _ h).mp (t.comp π.tendsto),h⟩

theorem sampleSpare {A} (h : RoleSpare U A) :
    ∀ᶠ j in W.f, RoleSpare (V j) (fun k => A (slice π j k)) := by
  obtain ⟨f,t,e⟩ := h
  exact (slice_eventually π e).mono fun _ e => ⟨f,t,e⟩

theorem sampleSwell {q a y d c} (h : Swell (x.machine m) (m.station U F) q a y d c) :
    ∃ g : J → ℝ, Tendsto g W.f (𝓝 c) ∧
      ∀ᶠ j in W.f, ∀ {w}, F.White w →
        Approaches (V j) F (fun k => y (slice π j k)) w →
        Swell (rowMachine π x m j) (rowStation π F m j) w (rowBatch π x m a j)
          (fun k => y (slice π j k)) (fun k => d (slice π j k)) (g j) := by
  obtain ⟨g,t,hg⟩ := sampleReal π h.mass
  refine ⟨g,t,?_⟩
  have b := h.marked
  filter_upwards [hg, slice_eventually π b.allowed.valid, slice_eventually π b.allowed.fits,
    slice_eventually π b.term, sampleSpare π b.regular.spare, slice_eventually π b.regular.regular,
    slice_eventually π b.badge]
    with j tj valid fits term spare reg badge w hw ap
  exact ⟨⟨⟨ap,⟨valid,fits⟩,term⟩,⟨spare,reg⟩,badge,bounded_above tj⟩,hw,tj⟩

theorem sampleBuoy {t : Buoy I K} (v : t.Valid (x.harbor U F m)) :
    ∀ᶠ j in W.f, ∀ {w}, F.White w →
      Approaches (V j) F (fun k => (t.bag (slice π j k)).width) w →
      (t.resize (slice π j) w).Valid (rowHarbor π x F m j) := by
  have f : t.toSticker.Focal (m.station U F) := v.focal
  obtain ⟨c,hv⟩ := v.holds
  filter_upwards [slice_eventually π hv, slice_eventually π f.allowed.valid,
    slice_eventually π f.allowed.fits, slice_eventually π f.marked,
    slice_eventually π f.gate, sampleSpare π f.roleSpare, slice_eventually π f.plain,
    slice_eventually π f.forMark, slice_eventually π f.strip, slice_eventually π f.same]
    with j holds val fits marked gate spare plain fm strip same w hw ap
  constructor
  · exact ⟨⟨⟨⟨hw,.from_approach ap le_rfl,⟨val,fits⟩,marked,gate,spare⟩,plain⟩,fm,strip,spare⟩,same⟩
  · exact ⟨c,holds⟩

theorem sampleApproaches {q y} (h : Approaches U F y q) {qs : J → Qty}
    (k : ∀ᶠ j in W.f, Approaches (V j) F (fun n => y (slice π j n)) (qs j)) :
    Approaches W F qs q where
  supports := h.supports
  current := k.mono fun _ e => e.supports
  le := by
    filter_upwards [k,slice_eventually π h.le] with j e f c
    exact ge_of_tendsto (tendsto_pi_nhds.mp e.tendsto c) (f.mono fun _ g => g c)
  tendsto := tendsto_pi_nhds.mpr fun c =>
    (rows_tendsto_iff _ (k.mono fun _ e => tendsto_pi_nhds.mp e.tendsto c)).mp
      ((tendsto_pi_nhds.mp h.tendsto c).comp π.tendsto)

theorem buoyApproaches {t : Buoy I K} (v : t.Valid (x.harbor U F m)) {qs : J → Qty}
    (k : ∀ᶠ j in W.f, (t.resize (slice π j) (qs j)).Valid (rowHarbor π x F m j)) :
    Approaches W F qs t.fare :=
  sampleApproaches π (v.focal.width.to_approach rfl)
    (k.mono fun _ e => e.focal.width.to_approach rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
