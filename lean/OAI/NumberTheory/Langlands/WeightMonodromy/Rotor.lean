module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Foundry
public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.Spool
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.API
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.TicketUL
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.ReferenceRays
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Strike
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Spooling pressure on a Stock

Given a family of canvases laid out by jet projections, restricting
to short slots at a chosen unramified anchor; and assuming zoomed
short tests can be provided there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open EN Thick Pulse MT Restr.Packet Arrows Filter
open scoped Topology

variable {K P : GField} {S : Stock P} {L : Loom (weights P)}
  {a : FinPlace P}

abbrev ZoomSeq (S : Stock P) (a : FinPlace P) :=
  (j : ℕ) → Zoom (S.loc a j)

/-- A zoom limit, with the geometry's regularity. -/
private lemma zooms [UltraResults] (m : S.Limit L) (Z : ZoomSeq S a) :
    ∃ G, Control G ∧ Split G ∧ Nonempty (GeoLimit (fun j => (Z j).geo) G) := by
  have hb : RateBound family.lens temp (fun j => (Z j).geo) := by
    intro A
    simp only [Zoom.rate]
    exact ⟨_, ((m.loc a).rate A).eventually_le_const (lt_add_one _)⟩
  obtain ⟨G, ⟨g⟩⟩ := UltraResults.geo _ _ _ hb
  have : ∀ j, Control (Z j).geo := fun j => (Z j).control
  have : ∀ j, Split (Z j).geo := fun j => (Z j).split
  exact ⟨G, g.control, g.split, ⟨g⟩⟩

variable (Z : ZoomSeq S a) {G : Geo kit}

private def rotor (v : Bool → FinPlace P) (c : ℝ) (j : ℕ) :=
  worldRelay (S.shop j).W a (Z j) v (fun _ => c / 2)

private def limitGeo (m : S.Limit L) (g : GeoLimit (fun j => (Z j).geo) G)
    (v : Bool → FinPlace P) (c : ℝ) : (i : Option Bool) →
    GeoLimit (fun j => (rotor Z v c j).geo i) (i.elim G (fun k => L.world.loc (v k)))
  | none => g
  | some k => m.loc (v k)

variable {v : Bool → FinPlace P} {c : ℝ}

private lemma carries [UltraResults] (m : S.Limit L) {g : GeoLimit (fun j => (Z j).geo) G}
    {r : Solar (L.world.loc a) G}
    (hr : SolarUL (m.loc a) g (fun j => (Z j).cool) r)
    (hv : (targets v c).Valid (weights P)) {A} (y : L.world.Refs (targets v c) A) :
    Carried (limitGeo Z m g v c) y (pullback L a r v c y) := by
  have hv' (j) : (targets v c).Valid (S.shop j).W.wt := (S.shop j).wt.symm ▸ hv
  intro ys hy
  change g.Rep (fun j => (Z j).cool ((S.shop j).W.sun a (dilate (∑ _ : Bool, c / 2)⁻¹
    ((S.shop j).W.minimizer (targets v c) (ys j))))) _
  rw [Fintype.sum_bool, add_halves]
  exact hr (m.sun a ((m.minimizer _ hv (Eventually.of_forall hv')
    (zs := ys) (z := y) hy).dilate _))

variable [EmAtlasTheorem] [AtlasTheorem]

/-- Spool from certification and projection hypotheses. No Ink yet. -/
theorem spool_stock [UltraResults] (m : S.Limit L) (a : FinPlace P) (h : K ≤ P)
    {C B : ℝ} (hC : 1 ≤ C)
    (hcert : ∀ X, B ≤ X → ∀ᶠ k in atTop, Certificate C X K k)
    (ha : 29 ≤ (a.p : ℕ))
    (hu : Slots.Uncolored K ((S.emb a).comp (GField.incl h)))
    {ds : S.JetSeq}
    (hds : ∀ b, ∀ᶠ j in U.f, ∃ hb : b ∈ S.s j,
      Jets.Physical (makeOptic ((S.shop j).input b hb)) (ds b j))
    (hzoom : ∀ (Z : ZoomSeq S a) {G : Geo kit} [Control G] [Split G]
      (g : GeoLimit (fun j => (Z j).geo) G),
        ∃ zs : (j : ℕ) → Jets (Z j).geo a.p,
          (∀ᶠ j in U.f, ∃ ha : a ∈ S.s j,
            Jets.Physical (zoomOptic ((S.shop j).input a ha) (Z j)) (zs j)) ∧
          Jets.ShortTests g (fun j => (zs j).slots K ((S.emb a).comp (GField.incl h))) a.p)
    {Cs : (v : FinPlace P) → Canvas L.desk K a.p v}
    (hp : ∀ v, (Cs v).phase.L = Real.log (v.p : ℕ))
    (F : (v : FinPlace P) → Jets.Projection (L.world.loc v) K a.p)
    (htest : ∀ b, (F b).Testing (m.loc b) (S.slots ds h b) (Cs b).phase)
    (hrd : ∀ b D x t, 0 ≤ t →
      L.read b (tile K a.p D).row 0 t ((Cs b).rect D x 0 t) = (F b).rect D x t) :
    Spool L Cs a C B := by
  obtain ⟨Z⟩ : Nonempty (ZoomSeq S a) :=
    ⟨fun j => Classical.choice (Zoom.nonempty _)⟩
  obtain ⟨G, gc, gs, ⟨g⟩⟩ := zooms m Z
  obtain ⟨r, hr⟩ := (m.loc a).solar g (fun j => (Z j).cool)
  obtain ⟨zs, hzs, hz⟩ := hzoom Z g

  intro q₀ v he r₀ ready ratio c hc hv
  let ramp (q : Query K) (i) := (F (v i)).ramp q.D q.J q.w (q.T / c)
  have cand (q : Query K) (hq : q.Ready Cs v B) (i) :
      Jets.Candidate (m.loc (v i)) (S.slots ds h (v i)) a.p q.D q.J q.w (q.T / c) (ramp q i) :=
    (htest _).candidate _ _ _ _ hq.pos (div_pos hq.T_pos hc) (hq.fit i)
  suffices ∀ q : Query K, q.Ready Cs v B → Thread L Cs a C q v c (ramp q) by
    refine ⟨fun j => ramp (q₀.tune (r₀ j)), fun j => this _ (ready j), fun j i => ?_⟩
    let σ := (S.emb (v i)).comp (GField.incl h)
    have hgeo : ∀ᶠ k in U.f, (S.slots ds h (v i) k).Geometry σ := by
      filter_upwards [hds (v i)] with k hk
      exact (hk.choose_spec.active K σ).toGeometry
    refine Jets.Candidate.ray hgeo (cand _ (ready (j+1)) i) (cand _ (ready j) i)
      (by norm_num) (by norm_num) ?_ (div_pos (ready _).T_pos hc) (div_pos (ready _).T_pos hc)
    rw [ratio]
    ring
  intro q hq
  unfold Thread
  intro X H μ
  have hH : 0 < H := div_pos hq.T_pos hc
  let y i := (F (v i)).ramp q.D q.J q.w H
  have hy (i) : Jets.Candidate (m.loc (v i)) (S.slots ds h (v i)) a.p q.D q.J q.w H (y i) :=
    cand q hq i
  refine ⟨G, r, ?_, gc, gs, hr.frost (fun j => (Z j).frost), ?_⟩
  · intro i
    refine ⟨(hy i).low, (hy i).high, ?_, area_candidate (hy i) hq.pos.le⟩
    exact ((htest _).ramp_le ..).trans (hrd _ _ _ _ hH.le).ge

  -- Finite channels and certificates.
  let s (j : ℕ) : Channels (rotor Z v c j) K :=
    worldChannels (S.shop j) S.emb a (Z j) v (fun _ => c / 2)
      (zs j) (fun i => ds (v i) j) K (GField.incl h)
  let many := ∀ i, Slots.Uncolored K ((S.emb (v i)).comp (GField.incl h))
  have hmany (e : v true = v false) : many := by
    intro i
    cases i
    · rwa [he]
    · rwa [e, he]
  have hsum : ∑ _ : Bool, c / 2 = c := by rw [Fintype.sum_bool, add_halves]
  have hs : ∀ᶠ j in U.f, Certified C q.X (s j) a.p many (steps q.w j) := by
    have hp' (i) : ↑((v i).p : ℕ) ≤ q.X := by
      simpa only [hp, Real.exp_log (Nat.cast_pos.mpr (v i).p.prop.pos)] using hq.prime i
    filter_upwards [(tendsto_steps_atTop hq.pos).eventually (hcert q.X hq.above),
      hds a, hzs, eventually_all.mpr (fun i => hds (v i))]
      with j hj ha' hz' hv'
    exact hj (S.shop j) S.emb a (Z j) v _ _ _ _ ha'.choose (fun i => (hv' i).choose)
      (S.paid j) ⟨_, ha'.choose_spec⟩ hz'.choose_spec (fun i => (hv' i).choose_spec)
      (by decide) (by rw [Shop.wt]; exact hv) (by rw [hsum]; exact hc) ha
      (he ▸ hp' false) hp' hu

  -- Apply TicketUL.
  let lab (i : Option Bool) := i.elim G (fun k => L.world.loc (v k))
  have : Control (lab none) := gc
  have : Split (lab none) := gs
  have : ∀ i, EmCore (lab (some i)) := fun i => inferInstanceAs (EmCore (L.world.loc (v i)))
  have ht := hq.tickets (G := lab) (M := limitGeo Z m g v c) hc (zero_le_one.trans hC)
    (by rw [hp, he]) (fun _ => hsum) hmany hs (y := y) hy
    (carries Z m hr hv _) hz
  rwa [he] at ht

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Stock

variable {P K : GField} (S : Stock P)

/-- Restrict the stock embedding. -/
def σ (h : K ≤ P) (v : FinPlace P) := (S.emb v).comp (GField.incl h)

lemma σ_norm (h : K ≤ P) (v : FinPlace P) (x : K) :
    ‖S.σ h v x‖ = (v.restrict (GField.incl h)).toPlace.abv x := by
  rw [FinPlace.abv_restrict, σ, RingHom.comp_apply, S.hemb]

lemma σ_comp {F : GField} (h : K ≤ P) (v : FinPlace P) (h' : F ≤ K) :
    (S.σ h v).comp (GField.incl h') = S.σ (h'.trans h) v := by
  ext x
  simp [σ, GField.incl]

lemma unram_mono (h : K ≤ P) {p : Nat.Primes}
    (hu : (FinPlace.ratEquiv.symm p).Unram P) :
    (FinPlace.ratEquiv.symm p).Unram K := by
  let := (GField.incl h).toAlgebra
  intro v hv
  obtain ⟨w, rfl⟩ := FinPlace.restrict_surjective (algebraMap K P) v
  rw [FinPlace.restrict_rat, FinPlace.p_restrict] at hv
  have he := hu w ((FinPlace.restrict_rat w).trans hv)
  rw [FinPlace.ramIdx_tower (L := K) ℚ rfl] at he
  exact Nat.eq_one_of_mul_eq_one_right he

open _root_.NumberField

lemma uncolored (h : K ≤ P) (v : FinPlace P) (hu : (FinPlace.ratEquiv.symm v.p).Unram K) :
    Slots.Uncolored K (S.σ h v) := by
  let w := v.restrict (GField.incl h)
  have he : w.restrict (algebraMap ℚ K) = FinPlace.ratEquiv.symm v.p := by
    rw [FinPlace.restrict_rat, FinPlace.p_restrict]
  intro a b hn
  have hi : a * b⁻¹ ∈ w.inertia ℚ := by
    intro x
    apply (w.abv_int_lt_one_iff _).mp
    specialize hn (b⁻¹ • x)
    rw [← map_sub, S.σ_norm] at hn
    change w.toPlace.abv (a (b⁻¹ x) - b (b⁻¹ x)) < 1 at hn
    change w.toPlace.abv (a (b⁻¹ x) - x) < 1
    simpa using hn
  rw [(FinPlace.unram_iff_inertia he).mp hu] at hi
  exact mul_inv_eq_one.mp hi

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Stock

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open Thick Arrows EN Restr.Packet

variable {K P : GField} {L : Loom (weights P)}
variable [EmAtlasTheorem] [AtlasTheorem]

/-- Grounding the anchor for the pressure theorem. -/
lemma grounded [DeskResults] (a : FinPlace P)
    {Cs : (v : FinPlace P) → Canvas L.desk K a.p v}
    (hl : ∀ v, (Cs v).Law L.stationary)
    (hp : (Cs a).phase.Valid)
    (he : (Cs a).phase.e = 1)
    (hL : (Cs a).phase.L = Real.log (a.p : ℕ))
    {F : Jets.Projection (L.world.loc a) K a.p}
    (hf : F.Precise (Cs a).phase a.p)
    (hrd : ∀ D x δ t, 0 ≤ δ → 0 ≤ t →
      L.read a (tile K a.p D).row 0 t ((Cs a).plus D x δ 0 t) = F.plus D x δ t) :
    Ground L.stationary Cs a := by
  refine ⟨L.flat, DeskResults.law L.regular, hl, hp, he, hL, ?_⟩
  intro D W hW _ x hx
  obtain ⟨t, ht, ht'⟩ := hf D x W hW (by simpa only [he, Nat.cast_one, mul_one] using hx)
  let δ : Digits := .single a.p W
  have hδ : 0 ≤ δ := Finsupp.single_nonneg.mpr hW.le
  have hd : L.desk.digits K a.p D δ = L.desk.digit K a.p D a.p W := by
    simp [Desk.digits, δ, Finsupp.support_single _ hW.ne']
  refine ⟨t, ht, (L.read_le_read a (tile K a.p D).row 0 t _ _).mp ?_⟩
  rw [← hd, ← (hl a).zero _ hδ, Canvas.rect, hrd _ _ _ _ le_rfl ht.le,
    hrd _ _ _ _ hδ ht.le]
  exact ht' t le_rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

/-!
## After interpolation: identifying cabinet projections with cues
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open EN Restr.Packet Arrows

variable {K P : GField} [EmAtlasTheorem] [AtlasTheorem] [Win.RoomAPI]
  {r : Restr.Request K P} {S : Stock P} {L : Loom (weights P)}

theorem Layer.agrees (m : S.Limit L) (ds : S.JetSeq)
    (F : (v : FinPlace P) → Jets.Projection (L.world.loc v) K r.anchor)
    (A : Layer r L) (ha : A.press.Law)
    (htest : ∀ v, (F v).Testing (m.loc v) (S.slots ds r.le v) (r.phase v))
    (hrd : ∀ v D x t, 0 ≤ t →
      L.read v (tile K r.anchor D).row 0 t ((A.canvas v).rect D x 0 t) = (F v).rect D x t) :
    A.Agrees m ds := by
  refine fun v => ⟨F v, htest v, ?_⟩
  intro D J w T hw hT hfit
  have hp := ha.ramp_mark hfit
  have hz := (htest v).candidate D J w T hw hT hfit
  let red := (L.windows v).readLocal (L.rooms v (tile K r.anchor D).row)
  change red ((F v).ramp D J w T) =
    (A.press.prism D v).needle (A.press.ink.stroke D (J.profile w)) T
  symm
  refine eq_of_le_of_rk_ge ((A.press.prism D v).needle_min hp hT.le ?_) ?_
  · intro t ht
    have hd := mul_nonneg hT.le (sub_nonneg.mpr ht.2)
    calc
      _ = red ((F v).rect D ((J.profile w).scale t) (T * (1 - t))) := by
        unfold Press.prism
        rw [AR.Room.prism_strip, ha.sp_stroke hfit ht.2, ← hrd _ _ _ _ hd]
        exact ((L.windows v).readLocal_read _ _).symm
      _ ≤ _ := by
        rw [← J.profile_mul hw.le, mul_comm T]
        exact (L.windows v).monotone_readLocal _ ((htest v).le_ramp D J w T t ht.1 ht.2)
  · rw [(A.press.prism D v).rk_needle hp hT.le, Band.mass_profile, max_eq_left hw.le]
    have e : rk (red ((F v).ramp D J w T)) = _ :=
      ((L.windows v).rk_readLocal ..).trans (hz.rank hT)
    rw [e]
    simp
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
