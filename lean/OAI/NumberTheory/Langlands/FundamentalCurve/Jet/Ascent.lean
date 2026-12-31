module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericLaws.GenericMore
import OAI.NumberTheory.Langlands.Profile.CylApprox
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Ascent tools
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Function

variable {R : Arith} {P : PrimePlaces R} {r : ℝ} {t : Tape P r}

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H]

variable {π : H →ₜ* G} {f : Profile G} {port : Port r} {w : ℝ}

open Filter Topology

/-- The generic construction is compatible if sections are. -/
theorem PacketMap.jetMap {l : t.Label G} {l' : t.Label H} {m : Sample P G} {m' : Sample P H}
    (h : PacketMap π l l') (hg : GenericLaws l m) (hg' : GenericLaws l' m')
    (theta : ∀ γ : ReturnGerm P, TimeGroup.map π (γ.theta m') = γ.theta m)
    (core : ∀ {C Y}, m.Core C Y → m'.Core C Y)
    (act : ∀ {C Y}, m.Core C Y → ∀ z, m'.act C z Y = m.act C (TimeGroup.map π z) Y)
    (sections : ∀ {C Y}, m.Core C Y → ∀ w, 0 ≤ w →
      (jetSource l).sections m w C Y = (jetSource l').sections m' w C Y) :
    JetMap π l m l' m' where
  toPacketMap := h
  theta := theta
  core := core
  act z hY := act hY z
  jet_eq hf hY := (hg.compare hg' hf (hf.pull h.surjective) hY
    (Profile.mass_pull _ _ h.surjective).symm (fun _ _ => (h.packet ..).symm)
    (fun _ => core) (fun _ => sections)).symm

variable [T2Space G] [SecondCountableTopology G]

theorem Port.Fits.approx (hf : port.Fits w f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : LieQuotient G in atTop, ∃ g : Profile q.G,
      port.Fits w g ∧ g.mass ≤ f.mass ∧ dist f (g.pull q.proj) < ε := by
  filter_upwards [f.eventually_approx hε] with q hq
  obtain ⟨g, -, hm, -, h⟩ := hq
  cases port with
  | tape => exact ⟨g, hm.le.trans hf, hm.le, h⟩
  | slot B =>
    have hf' : f ≤ B.profile := hf
    refine ⟨g ⊓ B.profile, inf_le_right, (Profile.mass_le_mass inf_le_left).trans hm.le, ?_⟩
    have : dist (f ⊓ B.profile) ((g.pull q.proj) ⊓ B.profile) < ε :=
      lt_of_le_of_lt (Profile.dist_inf_le ..) h
    rw [inf_eq_left.mpr hf'] at this
    exact this

/-- Ascent of the density hypothesis on thick profiles. -/
theorem wide_of_lie (l : t.Label G)
    (map : ∀ q : LieQuotient G, PacketMap q.proj (l.post q.proj) l)
    (wide : ∀ q : LieQuotient G, WideEnough (l.post q.proj)) : WideEnough l where
  thick B w := (map ⊥).thick ((wide ⊥).thick B w)
  dense {port u f} hu hm hf := by
    suffices f ∈ closure {g : Profile G | g.mass < u ∧ port.Thick l u g} by
      obtain ⟨g, h, ht⟩ := mem_closure_iff_seq_limit.mp this
      exact ⟨g, ht, h⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, g, hg, hgm, hd⟩ := (hf.approx (half_pos hε)).exists
    obtain ⟨gs, ht, hth⟩ := (wide q).dense hu (hgm.trans hm) hg
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht _ (half_pos hε)).exists
    refine ⟨(gs n).pull q.proj,
      ⟨(Profile.mass_pull _ _ q.proj_surjective).trans_lt (hth n).1, (map q).thick (hth n).2⟩, ?_⟩
    apply (dist_triangle_right _ _ (g.pull q.proj)).trans_lt
    rw [dist_pull _ _ q.proj_surjective]
    exact (add_lt_add hd hn).trans_eq (add_halves _)

open Tower Level

variable {B : Base} [B.R.Ambient] {T : Tower B} [SecondCountableTopology T.K]
    {t : Tape B.P r} [SetupAPI]

omit [SecondCountableTopology T.K] in
theorem prep_lie {q : LieQuotient T.K} {l : t.Label q.G} (hl : (lie q).IsTape l) :
    WideEnough l ∧ ∀ {f}, l.Regular f → Firm l f := by
  obtain ⟨-, m, -, -, ph⟩ := (isTape_lie _).mp hl
  exact ⟨ph.jetSetup.toWideEnough, fun {_} => ph.firm⟩

theorem prep_setup {L : T.Level} {l : t.Label L.K} (hl : L.IsTape l)
    (sep : l.Separation) (good : (jetSource l).Good L.sample 1)
    (map : ∀ {M} (h : M ≤ L), M.IsTape (l.post (projOfLE h)) →
      PacketMap (projOfLE h) (l.post (projOfLE h)) l) :
    Setup l L.sample where
  tape := hl.tape
  label := hl.label
  separation := sep
  good := good
  toWideEnough := by
    cases L with
    | lie q => exact (prep_lie hl).1
    | full =>
      exact wide_of_lie (G := T.K) l
        (fun q => map (le_full _) (hl.lie q))
        (fun q => (prep_lie (hl.lie q)).1)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
