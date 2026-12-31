module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Fee
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Collect the anchored charge envelopes

Given plates clear through d*u (d>0 arbitrary fixed), choose fineness
s large; can calibrate through depth s u for all small positive u.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive

open Analysis.Langlands
open Rates Filter FieldSetup Scope Real

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes}

private def climbs (s : ℝ) : ℕ := ⌈s ^ (0.015 : ℝ)⌉₊

private lemma math {p c d : ℝ} (hp : 2 ≤ p) (hc : 0 < c) (hd : 0 < d)
    (A : ℝ) (N L r : ℕ) :
    ∀ᶠ s in atTop,
      pot s 0.010 ≤ c * (d * p^(climbs s)) * exp (-1) ∧
      A * p^(N + climbs s * L + r) ≤ body s := by
  rw [eventually_and]
  constructor <;> apply Growth.atTopReal <;> intro U l hs <;>
    growth unfold [climbs, pot, body] [hp,hc,hd,hs]

open scoped _root_.Topology

private lemma small (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, a * u ≤ b := by
  have ht : Tendsto (fun u => a*u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ti : Tendsto (fun u => u) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ti.const_mul a
  exact ht.eventually (ge_mem_nhds hb)

variable {l : S.Scope p} {a : S.QuakeShape} {o : Bool} {t : S.clock.Color} {i : S.Leg}

open MGL

private lemma bars (kin : l.Kinematics) (ht : l.HeightLaws) (roof : S.RoofLaws)
    (i : S.Leg) (ho : Ordered p a o t) {J} (hJ : IsCompact J)
    (n : ℕ) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    ∀ᶠ s in atTop, ∀ᶠ u in 𝓝[>] 0,
      ∀ tag (y : (venue l a tag).Site o), Tethered y J n (d*u) r →
        ∀ j ∈ Set.Ico 0 (1:ℝ), ∃ m, Bar y.plate i t s (depth s u) j m := by
  obtain ⟨K,hK,H,hH,cover⟩ := roof.covers hJ
  obtain ⟨c,hc,N,hb⟩ := ht.bounds ‖t‖
  obtain ⟨C,_,hthick⟩ := ht.period_thick ‖t‖ n hK
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  filter_upwards [math hp hc hd (C*H) n (Fintype.card S.Leg) N] with s hs
  let scale := (p.val:ℝ)^climbs s
  have hsp : 0 < scale := pow_pos (lt_of_lt_of_le (by norm_num) hp) _
  filter_upwards [small (d*scale) hr, small (d*scale) (Digit.logP_pos p.val),
    self_mem_nhdsWithin] with u hur hup hu
  intro tag y hy j hj
  change 0 < u at hu
  let m := n + climbs s * Fintype.card S.Leg + N
  have hscale : d * u * scale = d * scale * u := by ring
  have hz : y.plate.Shallow (d*u*scale) := fun e =>
    Fr.ideal_anti (hscale.trans_le hur) (hy.shallow e)
  have he := ht.clear y.realized hy.clear (by positivity) (climbs s) hz
  have hg : y.plate.Thick n := ⟨d*u, by positivity, hy.clear⟩
  have hl : toAuto y.plate.h ∈ S.roof K H :=
    cover (y.toAuto_base.symm ▸ hy.label)
  refine ⟨m, fun v => kin.sane y.realized
    (kin.sorted (subset_closure ho) _).toReady _ _, ?_, ?_, ?_⟩
  · intro v
    refine (hb y.realized (by positivity) (hscale.trans_le hup) hz he le_rfl _ _ j le_rfl).mono ?_
    calc
      depth s u = pot s 0.010 * u := rfl
      _ ≤ c * (d*scale) * exp (-1) * u := mul_le_mul_of_nonneg_right hs.1 hu.le
      _ = c * (d*u*scale) * exp (-1) := by ring
      _ ≤ c * (d*u*scale) * exp (-j) := by gcongr; exact hj.2.le
  all_goals
    intro v
    exact (hthick hg hH hl le_rfl _ _ _).mono (by simpa using hs.2)

def Sings {l : S.Scope p} {q : l.Quake} {o : Bool}
    (y : q.Site o) (t : S.clock.Color) (s : ℝ) : Prop :=
  ∀ v b j, (y.path (S.dial t v) b j).Sane ∧
    (y.path (S.dial t v) b j).Bounded (body s)

/-- One packet bills, and worker stock sings. -/
structure OnPitch (ls : Bool → S.Scope p) (a : S.QuakeShape) (o : Bool)
    (i : S.Leg) (t : S.clock.Color) (J : Set (AutoSpace S.n F)) (n : ℕ)
    (d r γ s u : ℝ) (w : Sheet.Swatch Bool (S.Idx none)) : Prop where
  sings (x) {tag} {y : (venue (ls x) a tag).Site o}
    (hy : Tethered y J n (d*u) r) : Sings y t s
  bill (x) {tag} {y : (venue (ls x) a tag).Site o}
    (hy : Tethered y J n (d*u) r)
    {j : ℝ} (hj : j ∈ Set.Ico 0 (1:ℝ)) :
    SplitBill s (depth s u) γ w x (fun v => y.path (pattern i t v) none j)

private lemma sings (kin : l.Kinematics) (ht : l.HeightLaws)
    (ho : Ordered p a o t) {J} (hJ : IsCompact J) (n : ℕ) :
    ∀ᶠ s in atTop,
      ∀ tag (y : (venue l a tag).Site o) (d r), 0 < d → Tethered y J n d r →
        Sings y t s := by
  obtain ⟨C,_,h⟩ := ht.compact_bound ‖t‖ n hJ
  have : ∀ᶠ s in atTop, C ≤ body s := by
    apply Growth.atTopReal
    intro U _ hs
    growth unfold [body, pot] [hs]
  filter_upwards [this] with s hs
  intro tag y d r hd hy v b j
  exact ⟨kin.sane y.realized (kin.sorted (subset_closure ho) _).toReady _ _,
    (h y.realized ⟨d,hd,hy.clear⟩ (y.toAuto_base.symm ▸ hy.label) le_rfl _ _ _).mono hs⟩

lemma pitch (raw : Raw) {ls : Bool → S.Scope p}
    (kin : ∀ x, (ls x).Kinematics) (ht : ∀ x, (ls x).HeightLaws) (roof : S.RoofLaws)
    (ho : Clash ls a o i t) {J} (hJ : IsCompact J)
    (n : ℕ) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    ∃ γ > 0, ∀ᶠ s in atTop, ∀ᶠ u in 𝓝[>] 0,
      ∃ w, OnPitch ls a o i t J n d r γ s u w := by
  obtain ⟨γ,hγ,k,hk,hw⟩ := raw ho
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hw,
    eventually_all.mpr (fun x => bars (kin x) (ht x) roof i ho.ordered hJ n hd hr),
    eventually_all.mpr (fun x => sings (kin x) (ht x) ho.ordered hJ n)]
    with s hs hb hsings
  obtain ⟨w,hw⟩ := hs
  filter_upwards [small (pot s 0.010) (inv_pos.mpr hk),
    small (k * pot s 0.010) hr, eventually_all.mpr hb, self_mem_nhdsWithin] with u h1 h2 h3 hu
  change 0 < u at hu
  refine ⟨w, ?_, ?_⟩
  · intro x tag y hy
    exact hsings x _ y _ _ (by positivity) hy
  · intro x tag y hy j hj
    obtain ⟨m,hm⟩ := h3 x _ y hy j hj
    rw [mul_assoc] at h2
    exact hw x y.plate y.realized j hj (depth s u)
      (mul_pos (pot_pos ..) hu) h1
      (fun e => Fr.ideal_anti h2 (hy.shallow e)) m hm

end OAI.NumberTheory.Langlands.LatticeModifications.Hive
