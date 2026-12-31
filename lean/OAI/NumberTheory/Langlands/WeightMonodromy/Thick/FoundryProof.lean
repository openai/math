module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.FoundryAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.Spool
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Results
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.API
import OAI.NumberTheory.Langlands.WeightMonodromy.Rotor
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid

/-!
# Running the foundry

One family of cabinets underlies the request and its subfields. First
establish the inputs of the pressure theorem. Then assemble the resulting
inks, deriving coarse pricing uniformly since no request or field parameters
are fixed when choosing constants.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open EN Arrows Restr.Packet Fold Filter

section
variable {K P : GField} (S : Stock P) {L : Loom (weights P)}
    [EmAtlasTheorem] [AtlasTheorem]

private def site (h : K ≤ P) (v : FinPlace P) : Jets.Site K v.p :=
  ⟨S.σ h v, _, FinPlace.p_restrict .., S.σ_norm h v⟩

private abbrev Family (L : Loom (weights P)) :=
  (v : FinPlace P) → Jets.Cabinet L v v.p

variable (A : Family L)

private def canvas (h : K ≤ P) (a : FinPlace P) (v : FinPlace P) :=
  (A v).canvas (site S h v) a.p

private def proj (h : K ≤ P) (a : FinPlace P) (v : FinPlace P) :=
  (A v).projection (site S h v) a.p

variable {A S} {m : S.Limit L} {ds : S.JetSeq}
    (hA : ∀ v, (A v).Sound (m.loc v) (ds v))
    (a : FinPlace P) (h : K ≤ P)
include hA

private lemma readsRect (v D x t) (_ : 0 ≤ t) :
    L.read v (tile K a.p D).row 0 t ((canvas S A h a v).rect D x 0 t) =
      (proj S A h a v).rect D x t :=
  ((hA v).law (site S h v) a.p).read D x le_rfl t

private lemma pressurizes [UltraResults] [DeskResults] [MT.InputAPI]
    [MT.OpticAPI] [Jets.Entry] [Jets.Closeup] [Pressure.SpoolAPI]
    {C B : ℝ} (hC : 1 ≤ C)
    (hcert : ∀ X, B ≤ X → ∀ᶠ k in atTop, Pulse.Certificate C X K k)
    (hds : S.WithJets ds)
    (ha : 29 ≤ (a.p : ℕ)) (hu : (FinPlace.ratEquiv.symm a.p).Unram K) :
    Pressure.Ground L.stationary (canvas S A h a) a ∧
      Pressure.Pumps (canvas S A h a) a C B := by
  have hw v := (hA v).law (site S h v) a.p
  have hp v : (canvas S A h a v).phase = (site S h v).place.phaseData := (hw v).phase
  have hl v : (canvas S A h a v).phase.L = Real.log (v.p : ℕ) := by
    rw [hp, FinPlace.phaseData_L, (site S h v).over]; rfl
  have he : (site S h a).place.restrict (algebraMap ℚ K) = FinPlace.ratEquiv.symm a.p := by
    rw [FinPlace.restrict_rat, (site S h a).over]
  constructor
  · refine Pressure.grounded a (fun v => (hw v).canvasLaw) ?_ ?_ (hl a)
      (F := proj S A h a a) ?_ (fun D x _ t hd _ => (hw a).read D x hd t)
    · rw [hp]; exact FinPlace.phaseData_valid _
    · rw [hp]; exact (FinPlace.unram_iff he).mp hu
    · rw [hp]; exact (hw a).precise
  · refine Pressure.SpoolAPI.pumps (zero_le_one.trans hC)
      (DeskResults.law L.regular)
      (Pressure.spool_stock m a h hC hcert ha (S.uncolored h a hu)
        hds.physical ?_ hl (proj S A h a) ?_ (readsRect hA a h))
    · intro Z G gc gs g
      obtain ⟨zs, hz, hb⟩ := S.exists_zoomJets a Z
      have : ∀ j, Control (Z j).geo := fun j => (Z j).control
      have : ∀ j, Split (Z j).geo := fun j => (Z j).split
      exact ⟨zs, hz, Jets.Closeup.short g zs hb K _⟩
    · intro v
      rw [hp]
      exact (hw v).testing

end

public theorem foundryProof [UltraResults] [DeskResults] [MT.InputAPI]
    [MT.OpticAPI] [Jets.Entry] [Jets.Closeup] [Jets.Results] [Pulse.CertificationAPI]
    [Pressure.SpoolAPI] [Pressure.API]
    (coarse : ∀ {V : Type} {n : V → ℝ} {R : AR n} {d : Desk R}
      {p} {K : GField} {i : Ink d K p}, R.Flat → i.Law →
      ∀ {c}, (∀ F (h : F ≤ K), ∃ i' : Ink d F p, i'.Law ∧ i'.Proxy c ∧ i'.Under i h) →
      i.CoarseProxy c) :
    FoundryAPI := by
  obtain ⟨C, hC, hcert⟩ := Pulse.CertificationAPI.eventually_certificate
  obtain ⟨B, hB⟩ := eventually_atTop.mp hcert
  obtain ⟨c, hc, build⟩ := Pressure.API.interpolates C B hC
  refine ⟨c, hc, ?_⟩
  rintro _ _ _ K P ⟨h, pr, co, p⟩ hr S L m
  obtain ⟨a, rfl⟩ := FinPlace.p_surjective (K := P) p
  let r : Restr.Request K P := ⟨h, pr, co, a.p⟩
  obtain ⟨ds, hds⟩ := S.exists_withJets
  choose A hA using fun v => Jets.Results.produce L v (m.loc v) (ds v) (hds.built v)

  -- Interpolate for the request and each subfield separately.
  have allFields (F : GField) (g : F ≤ K) :=
    have hu := Stock.unram_mono g hr.unram
    have hh := pressurizes hA a (g.trans h) hC (fun X hx => hB X hx _) hds hr.large hu
    build hh.1 hh.2
  obtain ⟨i, hi, proxy, leak⟩ := allFields K le_rfl
  have hw v := (hA v).law (site S h v) a.p

  let T : Layer r L := ⟨i, canvas S A h a, a⟩
  have ht : T.press.Law :=
    ⟨hr, L.flat, DeskResults.law L.regular, hi, fun v => (hw v).canvasLaw,
      fun v => (hw v).contact, fun v => (hw v).phase, rfl⟩
  refine ⟨T, ds, ht, ⟨proxy, ?_, ?_⟩, hds,
    Layer.agrees m ds (proj S A h a) T ht (fun v => (hw v).testing) (readsRect hA a h)⟩
  · refine coarse L.flat hi.toLaw ?_
    intro F g
    obtain ⟨i', hi', proxy', _⟩ := allFields F g
    exact ⟨i', hi'.toLaw, proxy', a, _, _, hi'.paints a, hi.paints a,
      (hA a).under (w := site S (g.trans h) a) (w' := site S h a) g (S.σ_comp h a g) a.p⟩
  · change T.press.ink.Leakage c (r.phase a)
    rw [← ht.phase]
    exact leak

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
