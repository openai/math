module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Toast
public import OAI.NumberTheory.Langlands.LatticeModifications.Agency
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.DayRadio
import OAI.NumberTheory.Langlands.Plaque.Geo.OK.DriftLayers

/-!
# Making masks for heated projectors
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Terrain Supply Rates _root_.Filter _root_.Topology FieldSetup TorchBounds

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  [GenericKit.{0}] [VelocityKit.{0}]
  [HaveTrajectory] [NegativeAPI] [FeedbackKit] [AgencyAPI]
  (a : Antenna S B b f t)

lemma seasons (ha : a.Backed) :
    ∃ (A : a.Airspace) (n : ℕ) (r : ℝ),
    ∀ᶠ s in atTop, ∀ {D} (h : a.s.Wears D),
      ∀ᶠ i in a.s.U.f, ∀ c, a.On i c →
        ∀ T : Torch S D (a.s.m D i), T.Sealed s B t →
          a.Toast A n s r h c T := by
  obtain ⟨A⟩ := a.airspace
  have K : IsCompact (closure a.region) := a.s.blot.mask.property.compact
  obtain ⟨n,reach⟩ := a.reach K
  obtain ⟨C,hot⟩ := a.hot n
  obtain ⟨r,ring⟩ := (NegativeAPI.getGuard S t).contact
  refine ⟨A,n,r,?_⟩
  have sound : a.SoundWaves := a.sound_cond ha
  obtain ⟨f',e,hf,has⟩ := ha
  -- Uniform heat weeks throughout both antennas via each one's fleet.
  filter_upwards [hf.priceLaw.heat S.chassis, ring.heated,
    eventual_scale (u := a.s.u) A.pos ring.pos,
    cap_top.eventually (eventually_ge_atTop a.s.u),
    cap_top.eventually (eventually_ge_atTop (1/a.s.u)),
    body_top.eventually (eventually_ge_atTop C),
    mesh_lim.eventually (Plaque.Geo.OK.perturbations S.okLie.chart_ok.toLocal K)]
    with s week ringing scale hi lo fee pert D h
  obtain ⟨U,hU,grows⟩ := pert
  have still : Tendsto (fun i => (a.drift i)⁻¹) a.s.U.f (𝓝 1) := by simpa using a.still.inv
  filter_upwards [reach h, hot h, A.often, a.small_offsets h hU,
    still.eventually (eventually_mem_set.mpr hU), sound h n]
    with i reach hot ho sm drift taut c on T seal'
  refine ⟨seal', ?_, ho, scale, ring.pos, ringing _ seal'.fits.size.level_bound, ?_⟩
  · refine ⟨reach,on,?_,(hf.consistent (has i)).choir,⟨f',has i,?_⟩,scale.cap,hi,?_⟩
    · intro x hx
      refine ⟨(taut x hx).1,fun j => ?_⟩
      have ok := hot x hx (T.hire.leaf j) (T.hire.row j)
      exact ⟨ok.1,ok.2.mono fee⟩
    · have hel : ∀ u : Tuner, f'.tuner = u →
          ∀ q : Setup B.rates u S.chassis s, q.Fits →
            q.band.Listens f' q.m (Rates.cap s) (body s) q.g := by
        rintro _ rfl q fit
        exact week.listens fit
      exact @hel _ e (T.setup s B t) seal'.fits
    · exact (one_div_le (Rates.cap_pos _) a.s.pos).mpr lo
  · intro x hx b hb g hg z hne
    rw [mul_inv_rev,mul_assoc,← mul_assoc (a.drift i)⁻¹]
    exact grows _ drift _ (subset_closure hg) z hne _ (sm hx b hb)

public theorem torchMasks_cond (a' : Antenna S B b f t)
    (ha : a.Backed) (ha' : a'.Backed) (match' : a.Matched a') :
    a.TorchMasks a' := by
  obtain ⟨A,n,r,left⟩ := a.seasons ha
  obtain ⟨A',n',r',right⟩ := a'.seasons ha'
  have CO := a.l.dayK_isCO a.s.root
  obtain ⟨V,hV,cinders⟩ := (NegativeAPI.getGuard S t).cinder a.l n A.ceiling _
    CO.1 CO.2 (a.s.blot.foot a.l) a.s.light.reads
  filter_upwards [cinders,left,right] with s layers left right D h h'
  obtain ⟨Z,mesh,hZ⟩ := layers 0 a.region subset_closure
  have hf : D.f ⊆ f := h.face.symm ▸ a.sub
  choose N hN using fun (m) (T : Torch S D m) =>
    T.panels (B := B) (t := t) s hf a.region (a.CoalLayer A n s V) Z hZ mesh
  refine ⟨fun T => (N _ T).lights, ?_, ?_, ?_⟩
  · filter_upwards [left h] with i ok c on T ready
    exact (ok c on T ready).shields (hN _ T ready).1
  · have eq : a.region = a'.region := by unfold region; rw [match'.mask]
    filter_upwards [right h'] with i ok c on T ready
    exact (ok c on T ready).shields (eq ▸ (hN _ T ready).1)
  · filter_upwards [left h, a.still.eventually (eventually_mem_set.mpr hV)]
      with i ok hv c on T ready
    exact (ok c on T ready).glows (hN _ T ready).1 (hN _ T ready).2 hv

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
