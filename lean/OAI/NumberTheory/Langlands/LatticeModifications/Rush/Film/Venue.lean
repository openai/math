module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Direct
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy

/-!
# Active Film campaigns
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush

open Supply Travel Emission _root_.CategoryTheory Filter Topology
open scoped Ac


namespace Film

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}

abbrev Dials (q : Film l K S) := ∀ w, (q.year w).Buttons

abbrev Dials.buttons (d : q.Dials) (W : I → ℝ) : (q.years W).Buttons :=
  fun i => d (W i)

abbrev Dials.finalButtons (d : q.Dials) (W : J → ℝ) : (q.finalYears W).Buttons :=
  d.buttons _

structure Site (q : Film l K S) (δ : TempoBand frame) (d : q.Dials) (s : ℕ → ℕ)
    (F : Face) (t : Terrain l y) (w : ℝ) : Prop where
  time : δ.time tempo
  sunrise : (q.years fun _ => w).Sunrise δ (d.buttons _) s (q.patch fun _ => t) F

/-- Campaign at fixed stage band. -/
structure Active (q : Film l K S) (γ : TempoBand (stage V)) (d : q.Dials) (s : ℕ → ℕ)
    (F : Face) (T : J → Terrain l y) (W : J → ℝ) : Prop where
  ci : V.CI
  time : γ.time (finalTempo V)
  sunrise : (q.finalYears W).Sunrise γ (d.finalButtons _) s (q.finalPatch T) F
  rows : ∀ᶠ j in V.f, ∃ δ, q.Site δ d s F (T j) (W j)

variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}

lemma Site.pad {δ d s F t w} (h : q.Site (y := y) δ d s F t w) (sub : c ⊆ F) :
    (q.patch fun _ => t).Fits δ c F (q.pad F t) :=
  h.sunrise.landing sub h.time _

namespace Active
variable (h : q.Active γ d s F T W)
include h

lemma valid : tempo.Valid :=
  let ⟨_,δ,h⟩ := h.rows.exists
  δ.valid h.time

lemma pad (sub : c ⊆ F) :
    (q.finalPatch T).Fits γ c F (q.finalPad V F T) :=
  h.sunrise.landing sub h.time _

lemma festival (ne : c.Nonempty) (sub : c ⊆ F) :
    ∃ δ : J → TempoBand frame,
      (q.finalYears W).Festival (W := V) (Z := fun _ => frame) (.id _)
        γ δ (d.finalButtons W) s (q.finalPatch T) c F ∧
      Waves (W := V) (Z := fun _ => frame) (.id _) δ (finalTempo V) (fun _ => tempo) := by
  obtain ⟨δ,rows⟩ := V.eventually_exists.mp h.rows
  exact ⟨δ, ⟨h.ci,Function.bijective_id,⟨h.sunrise,ne,sub⟩,
    rows.mono fun _ a => ⟨a.sunrise,ne,sub⟩⟩,
    rows.mono fun j a => ⟨h.valid.sample V j,a.time⟩⟩

lemma choir [Serre.Available.{0}] (ne : c.Nonempty) (sub : c ⊆ F) :
    (q.finalYears W).Choir (W := V) (Z := fun _ => frame) (.id _)
      (d.finalButtons W) s c (q.finalPad V F T).data :=
  let ⟨_,f,v⟩ := h.festival ne sub
  f.choir (h.pad sub) v

lemma stock [Serre.Available.{0}] {D : Depot K} (l : D.Law) (ne : c.Nonempty) (sub : c ⊆ F) :
    (q.collection D V c F T W).Stock (c.light s) :=
  (h.choir ne sub).stock l

end Active
end Film
end OAI.NumberTheory.Langlands.LatticeModifications.Rush
