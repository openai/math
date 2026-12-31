module

public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Jets at arbitrary levels, including the full tower

The `Setup` of `PortAPI` even holds at the full level.
For `Firm` at that level use profiles pulled from Lie levels.
`JetMap` packages compatibility under changes of level **when**
the coarser-level label is also a valid witness.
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


theorem dist_pull (f g : Profile G) (h : Surjective π) :
    dist (f.pull π) (g.pull π) = dist f g := by
  rw [Profile.dist_eq_mass_sup_sub_inf, Profile.dist_eq_mass_sup_sub_inf,
    ← (f ⊔ g).mass_pull π h, ← (f ⊓ g).mass_pull π h]
  rfl

omit [IsTopologicalGroup G] in
theorem pull_box (B : Box r) (π : H →ₜ* G) :
    B.profile.pull π = B.profile := rfl

theorem Port.Fits.pull (hf : port.Fits w f) (h : Surjective π) :
    port.Fits w (f.pull π) := by
  cases port with
  | tape => rw [Port.fits_tape, f.mass_pull π h]; exact hf
  | slot B => exact fun z => hf _


theorem Port.Broad.pull (hf : port.Broad w f) (h : Surjective π) :
    port.Broad w (f.pull π) := by
  cases port with
  | tape => rw [Port.broad_tape, f.mass_pull π h]; exact hf
  | slot B => exact fun z => hf _

/-- Compatibility of packets; the coarse label is listed first. -/
structure PacketMap (π : H →ₜ* G) (l : t.Label G) (l' : t.Label H) : Prop where
  surjective : Surjective π
  packet (port : Port r) w (f : Profile G) :
    port.F l' w (f.pull π) = port.F l w f

variable {l : t.Label G} {l' : t.Label H}

namespace PacketMap

theorem kernel (h : PacketMap π l l') (w) (f : Profile G) :
    l'.kernel w (f.pull π) = l.kernel w f :=
  h.packet .tape w f

theorem slotK (h : PacketMap π l l') (B) (w) (f : Profile G) :
    l'.slotK B w (f.pull π) = l.slotK B w f :=
  h.packet (.slot B) w f

theorem regular_iff (h : PacketMap π l l') :
    l'.Regular (f.pull π) ↔ l.Regular f := by
  simp only [Tape.Label.Regular, h.slotK]

theorem firm (h : PacketMap π l l') (hf : Firm l f) :
    Firm l' (f.pull π) := by
  refine ⟨h.regular_iff.mpr hf.regular, fun {w w'} => ?_⟩
  rw [h.kernel, h.kernel, f.moment_pull π h.surjective, f.mass_pull π h.surjective]
  exact hf.affine

theorem thick (h : PacketMap π l l') (hf : port.Thick l w f) :
    port.Thick l' w (f.pull π) := by
  obtain ⟨g, hg, hl⟩ := hf.lsc
  exact ⟨h.firm hf.toFirm, hf.broad.pull h.surjective, g.pull π,
    (dist_pull _ _ h.surjective).trans hg, hl.comp (TimeGroup.map π).continuous⟩

end PacketMap

/-- Compatibility of jets. -/
structure JetMap (π : H →ₜ* G) (l : t.Label G) (m : Sample P G)
    (l' : t.Label H) (m' : Sample P H) : Prop extends PacketMap π l l' where
  theta (γ : ReturnGerm P) : TimeGroup.map π (γ.theta m') = γ.theta m
  core {C Y} : m.Core C Y → m'.Core C Y
  act {C Y} (z) : m.Core C Y → m'.act C z Y = m.act C (TimeGroup.map π z) Y
  jet_eq {port : Port r} {w f C Y} : port.Fits w f → m.Core C Y →
    jet l' m' port w (f.pull π) C Y = jet l m port w f C Y

namespace JetMap

variable {m : Sample P G} {m' : Sample P H}

theorem slotJet_eq (h : JetMap π l m l' m') (B) (w) {C Y} (hY : m.Core C Y) :
    slotJet l' m' B w C Y = slotJet l m B w C Y := by
  rw [slotJet, slotJet, ← pull_box B π]
  exact h.jet_eq (Port.fits_slot.mpr le_rfl) hY

end JetMap

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Jet Tower Level

class JetLevelAPI : Prop where
  setup {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L : T.Level} {l : t.Label L.K} :
    L.IsTape l → Setup l L.sample
  firm {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {q : LieQuotient T.K} {l : t.Label q.G} :
    (lie q).IsTape l → ∀ {f}, l.Regular f → Firm l f
  map {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L M : T.Level} {l : t.Label M.K} :
    M.IsTape l → ∀ h : L ≤ M, L.IsTape (l.post (projOfLE h)) →
      JetMap (projOfLE h) (l.post (projOfLE h)) L.sample l M.sample

variable [JetLevelAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L M : T.Level} {q : LieQuotient T.K}

namespace Tower.Level.IsTape

theorem jetSetup {l : t.Label L.K} (hl : L.IsTape l) : Setup l L.sample :=
  JetLevelAPI.setup hl

theorem firm {l : t.Label q.G} (hl : (Level.lie q).IsTape l) {f} :
    l.Regular f → Firm l f :=
  JetLevelAPI.firm hl

theorem jetMap {l : t.Label M.K} (hl : M.IsTape l) (h : L ≤ M)
    (hp : L.IsTape (l.post (projOfLE h))) :
    JetMap (projOfLE h) (l.post (projOfLE h)) L.sample l M.sample :=
  JetLevelAPI.map hl h hp

theorem firm_pull {l : t.Label M.K} (hl : M.IsTape l) (h : Level.lie q ≤ M)
    (hp : (Level.lie q).IsTape (l.post (projOfLE h))) {f}
    (hf : (l.post (projOfLE h)).Regular f) :
    Firm l (f.pull (projOfLE h)) :=
  (hl.jetMap h hp).firm (hp.firm hf)

variable {l : t.Label T.K}

theorem jetMap_lie (hl : (Level.full (T := T)).IsTape l) (q : LieQuotient T.K) :
    JetMap q.proj (l.post q.proj) (Level.lie q).sample l T.sample :=
  hl.jetMap (le_full _) (hl.lie q)

theorem firm_pull_lie (hl : (Level.full (T := T)).IsTape l) {f}
    (hf : (l.post q.proj).Regular f) :
    Firm l (f.pull q.proj) :=
  (hl.jetMap_lie q).firm ((hl.lie q).firm hf)

end Tower.Level.IsTape

namespace Tower.Atlas

variable (A : T.Atlas) [A.Valid]

theorem jetMap (h : L ≤ M) :
    JetMap (projOfLE h) (A.proj L) L.sample (A.proj M) M.sample := by
  rw [← A.proj_mono h]
  exact (A.proj_isTape M).jetMap h (by rw [A.proj_mono]; exact A.proj_isTape L)

end Tower.Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve
