module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.JetPrescription

/-!
# Frames on leaking compacta

Move divisors out by meromorphic functions on the compactum. Key:
from simple-pole functions, can realize a close pair.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Line

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

/-- Principal on a set. -/
def follows (W : Set S) : AddSubgroup (Divs S) where
  carrier := {D | ∃ f, ∀ x ∈ W, (bare S).Step f x (D x)}
  zero_mem' := ⟨1,fun _ _ => bare_frame.step⟩
  add_mem' := by
    rintro _ _ ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨_,fun x hx => (hf x hx).mul (hg x hx)⟩
  neg_mem' := by
    rintro D ⟨f,hf⟩
    exact ⟨f ^ (-1:ℤ),fun x hx => by simpa using (hf x hx).zpow (-1)⟩

variable {W : Set S} {y : S}

def dot (x : S) : Divs S := Finsupp.single x 1

lemma follows_out (hx : x ∉ W) : dot x ∈ follows W := by
  refine ⟨1,fun y hy => ?_⟩
  rw [dot, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hy hx)]
  exact bare_frame.step

lemma dot_delta (hh : Coord h x) :
    ∀ᶠ p : S × S in 𝓝 (x,x),
      (bare S).Step (delta h p.1) p.2 (dot p.1 p.2) := by
  obtain ⟨U,hU,hu⟩ := hh.2
  filter_upwards [continuousAt_snd.eventually hh.eventually,
    continuousAt_fst hU, continuousAt_snd hU]
  rintro ⟨y,z⟩ (hz : Coord h z) (hy : y ∈ U) (hz' : z ∈ U)
  change (bare S).Step (delta h y) z (dot y z)
  obtain rfl|hn := eq_or_ne z y
  · simpa [dot] using delta_step hz
  rw [dot, Finsupp.single_eq_of_ne hn]
  exact Frame.step ⟨bare_reg.mpr (hz.1.sub hol_const),
    sub_ne_zero.mpr (fun e => hn (hu hz' hy e))⟩

lemma Step.ev_dot (hf : L.Step f x (-1)) :
    ∀ᶠ z in 𝓝 x, L.Step f z (- dot x z) := by
  filter_upwards [eventually_nhdsWithin_iff.mp hf.ev_frame] with z hz
  obtain rfl|hn := eq_or_ne z x
  · simpa [dot]
  · simpa [dot,hn] using (hz hn).step

omit [ChartedSpace ℂ S] [IsSurface S] in
lemma punct_punct [T1Space S] {p : S → Prop} (h : ∀ᶠ y in 𝓝[≠] x, p y) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝[≠] y, p z := by
  filter_upwards [eventually_nhdsWithin_iff.mp
    (eventually_nhdsNE_eventually_nhds_iff.mpr h)] with y hy
  obtain rfl|hn := eq_or_ne y x
  · exact h
  · exact (hy hn).filter_mono nhdsWithin_le_nhds

lemma follows_close (hw : IsCompact W) (hf : (bare S).Step f x (-1))
    (hr : ∀ z ∈ W, z ≠ x → HolAt f z) :
    ∀ᶠ y in 𝓝 x, dot y - dot x ∈ follows W := by
  have hi : (bare S).Step f⁻¹ x 1 := by simpa using hf.zpow (-1)
  let h := (bare S).mend f⁻¹
  obtain ⟨hc,hz⟩ : Coord h x ∧ h x = 0 := hi.mend_coord
  let g (y z : S) := 1 - h y * f z
  suffices ∀ᶠ y in 𝓝 x, ∀ z ∈ W, (bare S).Step (g y) z (dot y z - dot x z) from
    this.mono fun y hy => ⟨_,hy⟩
  apply hw.eventually_forall_of_forall_eventually
  intro a ha
  by_cases hn : a = x
  · subst a
    have he : ∀ᶠ y in 𝓝[≠] x, h y * f y = 1 := by
      filter_upwards [hi.mero.mend_eq, hf.ev_ne] with y (hy : h y = (f y)⁻¹) hn
      exact hy ▸ inv_mul_cancel₀ hn
    filter_upwards [dot_delta hc, continuousAt_snd.eventually hf.ev_dot,
      continuousAt_snd.eventually (punct_punct he)] with p h1 h2 h3
    rw [sub_eq_add_neg]
    refine (h1.mul h2).congr ?_
    filter_upwards [h3] with z hz'
    exact (sub_mul ..).trans (congrArg (· - h p.1 * f z) hz')
  have ha' := hr a ha hn
  have hg : ContinuousAt (fun p : S × S => g p.1 p.2) (x,a) :=
    continuousAt_const.sub ((hc.1.continuousAt.comp (x := (x,a)) continuousAt_fst).mul
      (ha'.continuousAt.comp (x := (x,a)) continuousAt_snd))
  filter_upwards [hg.eventually_ne (show g x a ≠ 0 by simp [g,hz]),
    continuousAt_snd.eventually (hol_ev ha'),
    continuousAt_snd.eventually_ne hn,
    (continuousAt_snd.ne_iff_eventually_ne continuousAt_fst).mp hn] with p h1 h2 h3 h4
  rw [dot,dot,Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4, sub_zero]
  exact Frame.step ⟨bare_reg.mpr (hol_const.sub (hol_const.mul h2)), h1⟩

variable [CompactSpace S]

lemma dot_follows (hw : ComponentwiseProper W) (x : S) : dot x ∈ follows W := by
  obtain ⟨P,hp,h⟩ := hw.hits.small
  have out (a : S) (ha : a ∈ W) : a ∉ P := fun hz => h hz ha
  have loc : IsLocallyConstant (fun y => dot y ∈ follows W) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    by_cases ha : a ∈ W
    · obtain ⟨f,hf,_,hr⟩ := (bare S).needle hp (out _ ha) (-1)
      filter_upwards [follows_close hw.compact hf (fun z hz hn =>
        bare_reg.mp (hr _ (out _ hz) hn))] with y hy
      exact propext ⟨fun h => by simpa using sub_mem h hy,fun h => by simpa using add_mem hy h⟩
    · filter_upwards [hw.compact.isClosed.isOpen_compl.eventually_mem ha] with y hy
      exact propext (iff_of_true (follows_out hy) (follows_out ha))
  obtain ⟨y,hy,hn⟩ := hw.hits x
  rw [loc.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hy]
  exact follows_out hn

lemma all_follows (hw : ComponentwiseProper W) (D : Divs S) : D ∈ follows W := by
  induction D using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add _ _ h h' => exact add_mem h h'
  | single x k =>
    convert (follows W).zsmul_mem (dot_follows hw x) k using 1
    simp [dot,Finsupp.smul_single]

lemma true_divs (hs : ∀ x, L.TrueAt s x) :
    ∃ D : Divs S, ∀ x, L.Step s x (D x) := by
  choose k hk using fun x => hs x
  have hf : (Function.support k).Finite :=
    (finite_div hs).subset (fun x hx e => hx (le_antisymm
      (e.step.ge (hk x).low) ((hk x).ge e.step.low)))
  exact ⟨Finsupp.ofSupportFinite k hf,hk⟩

lemma exists_frame (hw : ComponentwiseProper W) (L : Line S) :
    ∃ e, ∀ x ∈ W, L.Frame e x := by
  obtain ⟨P,hp,-⟩ := hw.hits.small
  obtain ⟨s,hs,-⟩ := L.spikes hp
  obtain ⟨D,hD⟩ := true_divs hs
  obtain ⟨f,hf⟩ := all_follows hw (-D)
  exact ⟨L.mend (f*s),fun x hx => Step.mend (by simpa using (hf x hx).mul (hD x))⟩

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
