module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Avenue
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# The country produced from one-slot well prizes

This file is the interface to the geometric part of visibility.

The constants for visibility work *before* economic contacts are specified:
* A width overhead `K`, one can take `2/κ`.
* Parameters `C, γ` for a power estimate of cusp loss on masks.
  They can be chosen in terms of the cusp (`l`), the avenue depots and
  the prize loss parameter (`B`). `load` tells how.
Notably these do not require knowing the final cap cutoff.

For convenience both contacts and area are clipped to a given ambient mask.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace Hill

variable (h : Hill l)

abbrev Row := Avenue (l.setting Unit) h.shape
abbrev Shop := Arcade (l.setting Unit) h.shape h.Site

def area (c : Cell S) : ℝ :=
  (Offset.Haar S.n F S.b).real c

def country (g : h.Shop) (v : h.Row) (r C γ : ℝ)
    (Ω : Cell S) : Country h.Site (Cell S) where
  dim := h.shape.dim
  factor := g.scale / h.shape.dim.factorial / h.w.jacobian
  gross x := x^h.shape.dim * g.gross
  area c := area (c ⊓ Ω)
  earns := g.earns
  covers := h.Pledge (Set.range v.depot) r
  sufficient := h.Beats
  hit c := h.Hit (c ⊓ Ω)
  spoil := Spoil C γ

abbrev Sub (l : S.Scope p) := Subgroup ((l.roster Unit).JAll)

def volume (K : Sub l) : ℝ :=
  letI := l.action
  (l.geometry.pi Unit).vol.real (K : Set (Unit → l.J))

def weight (l : S.Scope p) : Set (l.setting Unit).D → ℝ :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.μ

structure Laurel (g : h.Shop) (v : h.Row) (r κ B : ℝ) : Prop where
  w : v.w = h.w
  shape : 0 < h.shape.dim
  prize : g.Prize v r κ B
  μ : g.μ = weight l
  vol : g.vol = volume
  well : g.well = h.well
  scale : 0 < g.scale
  gross : 0 ≤ g.gross

/-- Cusp loss coefficient. -/
def load (f : Sub l → ℝ) {T : Shape (l.roster Unit)}
    (v : Avenue (l.setting Unit) T) (B : ℝ) : ℝ :=
  B * ∑ i, f (v.depot i).stab

variable (l)

structure Forecast (γ : ℝ) (f : Sub l → ℝ) : Prop where
  gamma : 0 < γ
  positive (H) : 0 < f H
  sunny (h : Hill l) {g : h.Shop} {v : h.Row} {r κ B r₀ C K : ℝ}
    (hg : h.Laurel g v r κ B)
    (hr : 0 < r₀) (hC : load f v B ≤ C) (hK : 2 ≤ κ*K) (Ω) :
    (h.country g v r₀ C γ Ω).Sunny K

end Hill

class Advance : Prop where
  forecast {F : Type} [Field F] [NumberField F]
      {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p) :
      ∃ γ f, Hill.Forecast l γ f

namespace Hill

open Filter _root_.Topology
open scoped Matrix.Norms.Operator

open _root_.MeasureTheory in
private lemma eventually_control {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
    (μ : Measure X) [SFinite μ] {δ : ℝ} (f : X × X → ℝ)
    (hf : Continuous f) (h : ∀ z, f (z,z) < δ) :
    ∀ᶠ c : Jordan μ in Mask.tiny, ∀ g ∈ c, ∀ w ∈ c, f (g,w) ≤ δ := by
  have aux (z : X) : ∃ s ∈ 𝓝 z, ∀ g ∈ s, ∀ w ∈ s, f (g,w) ≤ δ := by
    have hz := h z
    obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp ((hf.tendsto _).eventually (ge_mem_nhds hz))
    exact ⟨_,inter_mem hu hv,fun _ hg _ hw => h ⟨hg.1,hw.2⟩⟩
  choose s hs hs' using aux
  rw [Mask.eventually_tiny]
  intro Ω
  rw [Mask.eventually_bits]
  filter_upwards [Ω.eventually_small s (fun z _ => hs z)] with _ h c hc'
  obtain ⟨z,-,hz⟩ := h c hc'
  exact fun _ hg _ hw => hs' z _ (hz (subset_closure hg)) _ (hz (subset_closure hw))

lemma eventually_narrow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c : Cell S in Mask.tiny, Narrow δ c := by
  have hc : Continuous S.offsetW :=
    Adele.continuous_real.generalLinearGroup_map.comp (S.W.continuous.comp Offset.continuous_adel)
  let f (z : Offset S.n F × Offset S.n F) :=
    ‖(S.offsetW (z.1 * z.2⁻¹)).val - 1‖
  have hf : Continuous f := by
    exact (((Units.continuous_val.comp hc).comp
      (continuous_fst.mul continuous_snd.inv)).sub continuous_const).norm
  exact eventually_control _ f hf (by intro z; simpa [f] using hδ)

lemma eventually_spoil {γ ε : ℝ} (C : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ c : Cell S in Mask.tiny, Spoil C γ c ε := by
  have h : Tendsto (fun δ : ℝ => C * δ^γ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => C * δ^γ) :=
      continuous_const.mul (continuous_id'.rpow_const (fun _ => Or.inr hγ.le))
    simpa [Real.zero_rpow hγ.ne'] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨δ,hδ,e⟩ := (eventually_mem_nhdsWithin.and (h.eventually (ge_mem_nhds hε))).exists
  filter_upwards [eventually_narrow (S := S) hδ] with _ hh
  exact ⟨δ,hδ,hh,e⟩

lemma Narrow.sub {δ : ℝ} {Ω c : Cell S} (h : Narrow δ Ω) (le : c ≤ Ω) :
    Narrow δ c :=
  fun _ hg _ hw => h _ (le hg) _ (le hw)

lemma Spoil.sub {C γ ε} {Ω c : Cell S} (h : Spoil C γ Ω ε) (le : c ≤ Ω) :
    Spoil C γ c ε := by
  obtain ⟨δ,hδ,n,e⟩ := h
  exact ⟨_,hδ,n.sub le,e⟩

lemma area_maskAdd : Mask.Add (@area F _ _ S) :=
  Jordan.maskAdd_real _

lemma area_clip (Ω : Cell S) : Mask.Add (fun c => area (c ⊓ Ω)) where
  bot := by rw [bot_inf_eq]; exact area_maskAdd.bot
  add := by
    intro c d h
    rw [inf_sup_right]
    exact area_maskAdd.add (h.mono inf_le_left inf_le_left)

variable (h : Hill l)

lemma not_hit_bot (t : ℝ) (z) : ¬ h.Hit ⊥ t z :=
  fun ⟨⟨_,hg,_⟩,_⟩ => Jordan.notMem_bot _ hg

lemma hit_sup (c d : Cell S) (t : ℝ) (z) :
    h.Hit (c ⊔ d) t z ↔ h.Hit c t z ∨ h.Hit d t z := by
  unfold Hit
  simp only [Jordan.mem_sup, or_and_right, exists_or]

end Hill

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
