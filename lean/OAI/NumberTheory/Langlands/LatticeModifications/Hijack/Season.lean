module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Field
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Atmospheric setup for an axial quote season
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Rates FieldSetup FieldSetup.Scope Real Filter _root_.Topology
set_option autoImplicit false

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {s : Bool} {X : q.Loupe (fun _ => s)}
variable {τ T : S.clock.Color} {V : S.clock.Panel → ℝ} {α ε δ : ℝ}
variable {g₀ D C : ℝ}

structure Locale (a : S.QuakeShape) (p : Nat.Primes) (s : Bool)
    (τ : S.clock.Color) (V : S.clock.Panel → ℝ) (g : ℝ) : Prop where
  ordinary : a.Ordinary
  speed (i) : 0 < V i
  uniform (i j) : S.clock.reads i = S.clock.reads j →
    tempo S τ V i = tempo S τ V j
  drop (j) :
    a.Clear (fun _ => s) p (tempo S τ V j * g) (S.clock.spreadAxes V)
  pos : 0 < g

structure Season (a : S.QuakeShape) (p : Nat.Primes) (s : Bool)
    (τ : S.clock.Color) (V : S.clock.Panel → ℝ)
    (g D C ε α δ : ℝ) (T : S.clock.Color) : Prop extends
    Locale a p s τ V g, Hum α (chill α) C ε where
  εlt : ε < 1
  tiny : α < 1/100
  width : δ ∈ Set.Ioo 0 ε
  norm : ‖T‖ ≤ D
  ordered : Ordered p a s T
  windy : ∀ j ∈ Set.Icc (-δ) δ, ∀ i, Wind S τ V g ε α i T j δ

variable {a : S.QuakeShape}

lemma locale (ha : a.Ordinary) (hn : S.clock.Native p (a.order s) V)
    (hv : ∀ i, V (.inl i) = S.clock.speed τ (.inl i)) :
    ∃ g, Locale a p s τ V g := by
  have base : a.Clear (fun _ => s) p 0 (S.clock.spreadAxes V) := hn.spreadAxes
  have small : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ j,
      a.Clear (fun _ => s) p (tempo S τ V j * g) (S.clock.spreadAxes V) := by
    refine eventually_all.mpr fun j => base.eventually tendsto_const_nhds ?_ tendsto_const_nhds
    have lim : Tendsto (fun g => g) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using lim.const_mul (tempo S τ V j)
  obtain ⟨g,d,pos⟩ := (small.and self_mem_nhdsWithin).exists
  have leg (i) : tempo S τ V (.inl i) = 1 :=
    (div_eq_one_iff_eq (S.clock.speed_pos τ (.inl i)).ne').mpr (hv i)
  refine ⟨g,ha,hn.pos,?_,d,pos⟩
  rintro (i|i) (j|j) h
  · rw [leg,leg]
  · cases h
  · cases h
  · cases h; rfl

lemma season (b : Locale a p s τ V g₀) (ht : Ordered p a s τ) (hD : ‖τ‖ < D)
    (hC : 0 ≤ C) (he : ε ∈ Set.Ioo 0 1) :
    ∃ α ∈ Set.Ioo 0 ε, ∃ δ ∈ Set.Ioo 0 ε, ∀ᶠ T in 𝓝 τ, Season a p s τ V g₀ D C ε α δ T := by
  have thin : ∀ᶠ α in 𝓝 (0:ℝ), 10^9 * α * (1+C) ≤ ε^2 := by
    have hc : Continuous (fun α => 10^9 * α * (1+C)) := by fun_prop
    exact hc.continuousAt.eventually (ge_mem_nhds (by simpa using pow_pos he.1 2))
  obtain ⟨α,⟨δ,hδ,w⟩,ha,hn,h⟩ :=
    ((windy ht.1.basic b.speed he.1 b.pos).and (Eventually.and (Ioo_mem_nhdsGT he.1)
      ((thin.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT
        (by norm_num : (0:ℝ) < 1/100))))).exists
  have hum : Hum α (chill α) C ε :=
    ⟨ha.1,he.1,he.2.le,hn,hC,
      ⟨by unfold chill; linarith [h.2],by unfold chill; linarith [h.1]⟩,
      by unfold chill; linarith [h.1]⟩
  refine ⟨α,ha,δ,hδ,?_⟩
  filter_upwards [w,ht.1.eventually,ht.2.eventually,
    continuous_norm.continuousAt.eventually (ge_mem_nhds hD)] with _ w h₁ h₂ n
  exact ⟨b,hum,he.2,h.2,hδ,n,⟨h₁,h₂⟩,w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
