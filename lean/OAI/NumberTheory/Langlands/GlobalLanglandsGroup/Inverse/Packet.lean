module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Tame
public import OAI.NumberTheory.Langlands.InverseDetect
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveAPI
public import OAI.NumberTheory.Langlands.RS.AutoFactors
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.MGL.UnipQ

/-!
# Whittaker packets for pole detection

Organization: construction of the packet (a good WaveInput in prescribed
local models); unfolding the wave against one constituent (with local models,
including a lift property at infinity); local zeta compatibility with FE.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open _root_.NumberField Filter RS MGL _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {σ : HilbDual (MGL n (Adele F))}

abbrev Pieces (F : Type) [Field F] [NumberField F] (n : ℕ) :=
  ∀ v : Place F, MGL n v.Comp → ℂ

structure ModelFinite (π : AutoFamily F n)
    (ψ : AddCharacter (Adele F)) (w : Pieces F n) : Prop where
  mem (v : FinPlace F) : w v ∈ BZ.Whittaker (ψ.loc v) (π v).rep.sm
  good : ∀ᶠ v : FinPlace F in cofinite,
    w v 1 = 1 ∧ ∀ k ∈ maxK n v.Comp, ∀ g, w v (g * k) = w v g

/-- Input Whittaker packet for test π; partners will instead be modeled
at infinity on an induced representation according to their cusp support. -/
structure Packet (π : AutoFamily F n) (ψ : AddCharacter (Adele F))
    (W : MGL n (Adele F) → ℂ) (w : Pieces F n) : Prop where
  input : WaveInput ψ W
  std (v) : ψ.loc v = stdCharacter v.Comp
  factored : Factored W w 1
  good : IsGoodWhittaker ψ⁻¹ (tilde W)
  wh (v) : (ψ.loc v).IsWhittaker (w v)
  finite : ModelFinite π ψ w
  infinite (v : InfinitePlace F) : w v ∈ Arch.Whittaker (ψ.loc v) (π v).rep

structure Partner (D : CuspSupport σ) (ψ : AddCharacter (Adele F)) (u : Pieces F n) : Prop where
  generic : σ.loc.Generic
  finite : ModelFinite σ.loc ψ u
  infinite (v : InfinitePlace F) : u v ∈ Arch.Whittaker (ψ.loc v) (D.D.ind v)

lemma partner_of_factors {D : CuspSupport σ} {ψ W u c x}
    (h : AutoFactors ψ σ.loc x W u c) (hl : D.Lifts x)
    (hx : ∀ v, x v ∈ (σ.loc v).rep.localSmooth)
    {d : FlathData σ} (hg : d.Good x) : Partner D ψ u := by
  let y (v : FinPlace F) : (σ.loc v).rep.sm :=
    ⟨_, (σ.loc v).rep.localSmooth_nonarch ▸ hx v⟩
  refine ⟨h.generic, ⟨?_, ?_⟩, ?_⟩
  · intro v
    obtain ⟨L, hL, _, e⟩ := h.finite v
    rw [show u v = _ from funext (e (y v) rfl)]
    exact BZ.whittaker_mem hL _
  · filter_upwards [Place.eventually_iff_finite.mp (Eventually.and h.factored.normalized
      (Eventually.and hg d.eventually_base))] with v hv
    obtain ⟨hn, he, hk⟩ := hv
    rw [← he] at hk
    refine ⟨hn 1 (Subgroup.one_mem _), fun k hkv g ↦ ?_⟩
    have ey : (σ.loc v).rep.sm.ρ k (y v) = y v := by
      exact Subtype.ext (hk k hkv)
    obtain ⟨_, _, _, e⟩ := h.finite v
    rw [e (y v) rfl, e (y v) rfl, SmRep.ρ_mul, ey]
  · intro v
    obtain ⟨L, hL, _, e⟩ := h.infinite v
    obtain ⟨z, hz⟩ := hl v
    have eu : u v = Arch.coeff (L.comp (D.arch v)) z := by
      ext g
      rw [e _ hz g, Arch.coeff_apply, ContinuousLinearMap.comp_apply, D.intertwines]
    rw [eu]
    apply Arch.coeff_mem
    intro g a
    rw [ContinuousLinearMap.comp_apply, D.intertwines]
    exact hL g _

abbrev uq (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Place F) :
    Measure (MGL n v.Comp) := unipLocalQ n v.Comp

variable {S : Finset (FinPlace F)}

def dualRow (ψ : AddCharacter (Adele F)) (r : WaveRow n S) (v : Place F) :
    (Fin n → v.Comp) → ℂ := (ψ.loc v).fourierVec (r.Φ v)

section

variable (π : AutoFamily F n) (D : CuspSupport σ)
  (ψ : AddCharacter (Adele F)) (w u : Pieces F n) (r : WaveRow n S)

def shiftGamma (v : Place F) : MerUnits :=
  ∏ i, (pairGamma (π v) ((D.D.τ i).loc v)).translate (D.D.b i)

def Compatible (v : Place F) (η : ℂ) : Prop :=
  ‖η‖ = 1 ∧ ∃ I I', PairLaw (uq F n v) (w v) (u v) (r.Φ v) (dualRow ψ r v) (Strong S v)
    (Mer.const η * (shiftGamma π D v : Mer)) I I'

def Standard (v : Place F) : Prop :=
  ∀ᶠ z in comap Complex.re atTop,
    ieq (uq F n v) (w v) (u v) (r.Φ v) z =
      (∏ i, ((π.pair (D.D.τ i).loc).localFactor v).translate (D.D.b i)) z

end

variable (F n)

/-- Construct Whittaker packet for detection. -/
def Construction : Prop :=
  ∀ ⦃S⦄ (π : AutoFamily F n), Test S π → ∃ ψ W w, Packet π ψ W w

/-- Unfold and factor. First case: vanishing Whittaker period (only
need vanishing energy in the primal). -/
def Collapse : Prop :=
  ∀ ⦃S⦄ {π : AutoFamily F n} {ψ W w}, Packet π ψ W w → ∀ (r : WaveRow n S)
    (σ : HilbDual (MGL n (Adele F))) x φ, pureSpectral σ x φ →
    ∀ D : CuspSupport σ, D.Lifts x →
      (∀ a, energy (scalarWave (r.a W) φ) a = 0) ∨
      ∃ u c, Partner D ψ⁻¹ u ∧
        Unfolds (uq F n) w u r.Φ c (scalarWave (r.a W) φ) ∧
        Unfolds (uq F n) (fun v ↦ tilde (w v)) (fun v ↦ tilde (u v)) (dualRow ψ r) c
          (scalarWave (r.a' ψ W) (φ ∘ contragredient))

def FiniteAnalysis : Prop :=
  ∀ ⦃S⦄ {π : AutoFamily F n} {ψ W w u}
    {σ : HilbDual (MGL n (Adele F))} {D : CuspSupport σ},
    Test S π → Packet π ψ W w → Partner D ψ⁻¹ u → Tame D → ∀ r : WaveRow n S,
    ∃ η : FinPlace F → ℂ, (∀ v, Compatible π D ψ w u r v.toPlace (η v)) ∧
      ∀ᶠ v : FinPlace F in cofinite, η v = 1 ∧ Standard π D w u r v

def ArchAnalysis : Prop :=
  ∀ ⦃S⦄ {π : AutoFamily F n} {ψ W w u}
    {σ : HilbDual (MGL n (Adele F))} {D : CuspSupport σ},
    Test S π → Packet π ψ W w → Partner D ψ⁻¹ u → Tame D → ∀ (r : WaveRow n S)
      (v : InfinitePlace F), ∃ η, Compatible π D ψ w u r v η

variable {F n} in
theorem violation (hc : Construction F n) (hu : Collapse F n)
    (hf : FiniteAnalysis F n) (ha : ArchAnalysis F n)
    (ht : ∀ {σ : HilbDual (MGL n (Adele F))} (D : CuspSupport σ), σ.loc.Generic → Tame D)
    (hw : WaveObstacle F n)
    {S} {π : AutoFamily F n} (h : Test S π) :
    ∃ᶠ b in atTop, ∀ C, C ≠ ⊤ → ¬ Estimate S π b C := by
  obtain ⟨ψ, W, w, p⟩ := hc π h
  apply Eventually.frequently
  filter_upwards [hw p.input S] with b hb
  intro C hC e
  obtain ⟨r, σ, x, φ, hφ, ⟨D, hx⟩, gap⟩ := hb C hC
  apply gap.lt.not_ge
  rcases hu p r σ x φ hφ D hx with hzero|⟨u, c, q, eq, eq'⟩
  · exact (hzero _).le.trans bot_le
  have ht := ht D q.generic
  obtain ⟨ηf, hηf, good⟩ := hf h p q ht r
  choose ηa hηa using ha h p q ht r
  let η : Place F → ℂ
    | .finite v => ηf v
    | .infinite v => ηa v
  have compat (v) : Compatible π D ψ w u r v (η v) := by
    cases v with
    | finite v => exact hηf v
    | infinite v => exact hηa v
  exact e.apply _ D.D.pos _ _ ht.shift eq eq' η (fun v ↦ (compat v).1)
    (fun v ↦ (compat v).2) good

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
