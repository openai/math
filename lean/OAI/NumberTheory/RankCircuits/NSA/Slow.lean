/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import Mathlib.Order.Filter.CountableInter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth


/-- All sufficiently slow positive infinitesimal ε (i.e., above some infinitesimal cutoff). -/
def Slow : Filter ℝˢ where
  sets := {s | ∃ c : ℝˢ, (c ≺ 1) ∧ ∀ ε, 0 < ε → (ε ≺ 1) → c ≤ ε → ε ∈ s}
  univ_sets := ⟨0, by trop, fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨c,h,u⟩ sub
    exact ⟨c,h,fun ε p t r => sub (u ε p t r)⟩
  inter_sets := by
    rintro _ _ ⟨c,h,u⟩ ⟨d,g,v⟩
    exact ⟨max c d,by trop,fun ε p t r =>
      ⟨u ε p t ((le_max_left _ _).trans r),v ε p t ((le_max_right _ _).trans r)⟩⟩

/-- All sufficiently slow positive infinite q (i.e., below some infinite cutoff). -/
def Swell : Filter ℝˢ := Slow.map (·⁻¹)

theorem eventually_slow_iff {P : ℝˢ → Prop} :
    (∀ᶠ ε in Slow, P ε) ↔ ∃ c : ℝˢ, (c ≺ 1) ∧ ∀ ε, 0 < ε → (ε ≺ 1) → c ≤ ε → P ε :=
  Iff.rfl

instance : Slow.NeBot := by
  rw [neBot_iff]
  intro eq
  obtain ⟨c,h,u⟩ := (eventually_slow_iff (P := fun _ => False)).mp (eq.symm ▸ eventually_bot)
  obtain ⟨ε,p,t⟩ := Scale.exists_tiny ⊥
  exact u (max c ε) (by trop only [p]) (by trop only [h,t]) (le_max_left ..)

instance : Swell.NeBot := by unfold Swell; infer_instance

private theorem upper_seq_tiny (c : ℕ → ℝˢ) (h : ∀ i, c i ≺ 1) :
    ∃ b : ℝˢ, (b ≺ 1) ∧ ∀ i, c i ≤ b := by
  let v := (⊥ : Scale).v
  obtain ⟨b,hb⟩ := saturation (I := ℝˢ) (fun i b => c i ≤ b ∧ |b| < (v ^ i)⁻¹)
    (fun i => by legal) (by
      intro n
      obtain ⟨j,_,m⟩ := Finset.exists_max_image (Finset.range (n+1)) c (by simp)
      have t : (⊥ : Scale).Tiny (c j) := by trop only [h j]
      exact ⟨c j, fun i hi => ⟨m _ (Finset.mem_range.mpr (by omega)), Scale.tiny_iff.mp t _⟩⟩)
  have t : (⊥ : Scale).Tiny b := Scale.tiny_iff.mpr (fun n => (hb n).2)
  exact ⟨b,by trop only [t],fun n => (hb n).1⟩


instance : CountableInterFilter Slow where
  countable_sInter_mem := by
    intro S h m
    rcases S.eq_empty_or_nonempty with e | hs
    · rw [e, Set.sInter_empty]
      exact Slow.univ_sets
    obtain ⟨f,rfl⟩ := h.exists_eq_range hs
    choose c hc u using fun i => (eventually_slow_iff (P := (· ∈ f i))).mp (m _ ⟨i,rfl⟩)
    obtain ⟨b,t,hb⟩ := upper_seq_tiny c hc
    refine ⟨b,t,fun ε p q e => Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    exact u i ε p q ((hb i).trans e)

instance : CountableInterFilter Swell := by unfold Swell; infer_instance

theorem slow_pos : ∀ᶠ ε in Slow, 0 < ε := ⟨0,by trop,fun _ p _ _ => p⟩
theorem slow_tiny : ∀ᶠ ε in Slow, ε ≺ 1 := ⟨0,by trop,fun _ _ q _ => q⟩
theorem slow_ge {c : ℝˢ} (h : c ≺ 1) : ∀ᶠ ε in Slow, c ≤ ε := ⟨_,h,fun _ _ _ => id⟩

theorem via_slow {P : ℝˢ → Prop} (h : ∀ᶠ ε in Slow, P ε⁻¹) : ∀ᶠ q in Swell, P q := h
theorem via_swell {P : ℝˢ → Prop} (h : ∀ᶠ q in Swell, P q⁻¹) : ∀ᶠ ε in Slow, P ε :=
  by simpa only [Swell, eventually_map, inv_inv] using h


theorem swell_pos : ∀ᶠ q in Swell, 0 < q := via_slow (slow_pos.mono fun _ p => inv_pos.mpr p)
theorem swell_inf : ∀ᶠ q in Swell, 1 ≺ q :=
  via_slow ((slow_pos.and slow_tiny).mono fun _ h => by trop)

theorem swell_le {c : ℝˢ} (hc : 0 < c) (h : 1 ≺ c) : ∀ᶠ q in Swell, q ≤ c := by
  apply via_slow
  filter_upwards [slow_pos, slow_ge (c := c⁻¹) (by trop)] with ε p g
  exact (inv_le_comm₀ p hc).mpr g

theorem swell_tiny {x : ℝˢ} (h : x ≺ 1) : ∀ᶠ q in Swell, x ≺ₐ[q] 1 := by
  obtain ⟨k,hk⟩ := saturation (I := ℝˢ)
    (fun n q => 2 ^ n < q ∧ max 2 |q| ^ n * |x| < |(1:ℝˢ)|)
    (fun _ => by legal)
    (by
      intro n
      refine ⟨2 ^ (n+1), fun m hmn => ⟨pow_lt_pow_right₀ (by norm_num) (by omega), ?_⟩⟩
      have a : (⊥ : Scale).Mod (2 ^ (n+1)) := Scale.Mod.pow (by trop) _
      have b : (⊥ : Scale).Mod (max 2 |2 ^ (n+1)| ^ m) := Scale.Mod.pow (by trop) _
      trop only [b,h])
  have pk : 0 < k := lt_trans (by norm_num) (hk 0).1
  have g : 1 ≺ k := by
    rintro ⟨n,hn⟩
    norm_num [abs_of_pos pk] at hn
    exact (hk n).1.not_ge hn
  have t : x ≺ₐ[k] 1 := by
    rintro ⟨n,hn⟩
    exact (hk n).2.not_ge hn
  filter_upwards [swell_pos,swell_le pk g] with q p w
  trop only [t,w,p]

theorem swell_lt (G : Scale) (h : ⊥ < G) : ∀ᶠ q in Swell, 1 ≺ₐ[q] G.v := by
  filter_upwards [swell_tiny (x := G.v⁻¹) (by trop)] with q e; trop

theorem slow_tiny' {x : ℝˢ} (h : x ≺ 1) : ∀ᶠ ε in Slow, x ≺ₐ[ε⁻¹] 1 :=
  swell_tiny h

theorem slow_lt (G : Scale) (h : ⊥ < G) : ∀ᶠ ε in Slow, 1 ≺ₐ[ε⁻¹] G.v :=
  swell_lt G h
