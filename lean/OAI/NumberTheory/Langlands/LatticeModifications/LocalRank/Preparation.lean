module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Slice
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Shallow
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Anchoring
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Inquill
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Prepare a family of seed patches
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
open Filter FieldSetup Scope
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable {q : l.Quake} {s : Bool}

lemma window_mul (x : q.Loupe (fun _ => s)) (g : Offset S.n F) (w : l.Window) :
    (address x g).window w = (address x (g * w.1)).window (1,w.2) := by
  let := l.action
  have shift : l.geometry.shift (x.addr g) w.1 =
      l.geometry.shift (x.addr (g * w.1)) 1 := by
    change (Offset.adel _)⁻¹ • _ = (Offset.adel _)⁻¹ • _
    simp [Quake.Loupe.addr, mul_smul]
  unfold address Quake.Site.window view Plaque.Geo.view
  simp only [shift]

lemma samePoint_of (x y : q.Loupe (fun _ => s)) (g h : Offset S.n F) (w : l.Window)
    (hc : ((address (crop x) g).window w).Common (address (crop y) h))
    (hr : Quake.SameReduction ((address (crop x) g).window w).string
      (address (crop y) h).string) :
    SamePoint (address x (g * w.1)) (address y h) := by
  rw [window_mul] at hc hr
  exact ⟨_, rfl, hc, hr⟩

lemma prepare (l : S.Scope p) (N : ℕ) (m : Masks S) :
    ∃ n, ∀ H ∈ 𝓝 (1 : Offset S.n F), ∃ (τ : Type) (_ : Fintype τ),
    ∀ {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {r : Station I l y}
      {k : ℕ} {b : Bunch r k}, b.InTier U N → b.Separated U → b.masks = m →
    ∀ {c : ℝ}, c < 1 →
      ∃ (t : τ → Jordan (Offset.Haar S.n F S.b)), ∃ V ∈ 𝓝 (1 : Offset S.n F),
      c * b.area ≤ ∑ a, (Offset.Haar S.n F S.b).real (t a) ∧
      ∀ᶠ i in U.f, ∃ P : τ → SeedPatch (((r.v i).quake k).solo b.side) b.side,
        (∀ a, (P a).mask = t a) ∧
        (∀ a, (P a).Snug n n H) ∧
        Pairwise (fun a d => (P a).Apart (P d) V) ∧
        (∀ u a x, together x b.side ∈ (P a).room u b.z → x ∈ b.room u i) := by
  obtain ⟨n, hn, hex⟩ := ((eventually_ge_atTop N).and (eventually_all.mpr
    fun a => expand_level (S := S) (m.2 a) N)).exists
  refine ⟨n, fun H hH => ?_⟩
  have : MeasureTheory.Measure.Regular (Offset.Haar S.n F S.b) :=
    MeasureTheory.Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨τ,inst,f,hp⟩ := subdivision (fun a => (m.2 a).piece false) hH
  refine ⟨τ,inst,?_⟩
  intro y I U r k b h hs eq c hc
  subst m
  obtain ⟨t,V,hV,ha,hsmall,hin,hsep⟩ := hp hc
  simp only [Patch.area_false] at ha
  change ∀ a, ∀ x ∈ t a, ∀ w ∈ V, x*w ∈ interior (interior (b.mask (f a) : Set _)) at hin
  simp only [interior_interior] at hin
  refine ⟨t,V,hV,ha,?_⟩
  have hin0 a g hg := by simpa using hin a g hg 1 (mem_of_mem_nhds hV)
  filter_upwards [h,hs] with i hi hs
  choose x hx h using hi
  refine ⟨fun a => ⟨crop (x (f a)), t a⟩, fun _ => rfl, ?_, ?_, ?_⟩
  · refine fun a => ⟨fun _ => ((h _).mono hn).bound b.side, ?_, hsmall a⟩
    exact fun g hg => hex _ _ (h _).label _ (interior_subset (hin0 a g hg))
  · intro a d ne g hg g' hg' w hw hcom hr
    obtain ⟨e,u⟩ := hs _ _ _ (hx _) _ (hx _) _ (hin a g hg _ hw) _ (hin0 d g' hg')
      (samePoint_of _ _ _ _ w hcom hr)
    exact ne (hsep a d e g hg _ hw (u ▸ hg'))
  · rintro u a y ⟨hshell,g,hg,e⟩
    exact ⟨_, _, hx _, shell_of_together hshell, g, interior_subset (hin0 a g hg), e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
