module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.Spotlight
import OAI.NumberTheory.Langlands.Tiling

/-!
# Short-offset shadows and uniqueness

For the finitary arguments it's convenient to exclude *shadows*:
any possible match with controlled arithmetical window and tiny real window,
whether or not it causes a detector to miss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL

def UniformRoof {F : Type} [Field F] [NumberField F] (S : FieldSetup F) : Prop :=
  ∃ K : Set (FinGL S.n F), IsCompact K ∧ ∀ D, IsCompact D → ∃ H ≥ 1, D ⊆ S.roof K H

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Filter _root_.Topology Set Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {s : Bool}

namespace Quake.Site

def Shadow (U : Set l.J) (r : ℝ) (x y : q.Site s) : Prop :=
  ∃ w : l.Window, w.2.1 ∈ U ∧ w.1 ∈ S.chart.cube r ∧ (x.window w).Common y

/-- Equivalent marking records up to an archimedean shift. -/
def Tracks (x : q.Site s) (g : Offset S.n F) (y : q.Site s) : Prop :=
  ∀ w : l.Window, (x.window ((g, 1) * w)).Common (y.window w)

end Quake.Site

open Quake.Site

variable (l) in
/-- Spaced offsets within a tiny plaque have no common shadow. -/
def SharpShadows (D : Set (AutoSpace S.n F)) (U : Set l.J) (V : Set (Offset S.n F))
    (r : ℝ) : Prop :=
  ∀ {q : l.Quake} {s} {x y : q.Site s}, x.label ∈ D →
    ∀ g ∈ V, g ∉ S.chart.cube (3 * r) → x.Tracks g y →
    ∀ z, Shadow U r x z → ¬ Shadow U r y z

variable [HaveTrajectory]

theorem sharpShadows (l : S.Scope p) {D} (hD : IsCompact D) {U} (hU : IsCompact U) :
    ∃ V ∈ 𝓝 1, ∀ᶠ r in 𝓝[>] 0, l.SharpShadows D U V r := by
  obtain ⟨W, hW, hu⟩ := l.detection.unique hU hD
  obtain ⟨V, hV, hv⟩ := exists_nhds_one_split hW
  have h := S.okLie.chart_ok.toLocal
  refine ⟨V, hV, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.near_cube (P := fun g ↦ g ∈ V ∩ W)
    (inter_mem hV hW)), h.recenter tendsto_id tendsto_id] with r hr hm
  rintro q s x y hx g hg hfar htrack z ⟨w, hw, hc, hx'⟩ ⟨u, hu', hc', hy⟩
  have hxy := htrack u
  have he : w = (g, 1) * u := by
    apply hu hx
    · exact ⟨(hr _ hc).2, hw⟩
    · exact ⟨hv _ hg _ (hr _ hc').1, by change 1 * u.2.1 ∈ _; rwa [one_mul]⟩
    · exact Prod.ext (hx'.1.trans (hy.1.symm.trans hxy.1.symm))
        (hx'.2.trans (hy.2.symm.trans hxy.2.symm))
  have he' : w.1 = g * u.1 := congrArg Prod.fst he
  apply hfar
  rw [← mul_inv_eq_of_eq_mul he', show 3 * r = r + 2 * r by ring]
  exact hm.2 (mul_mem_mul hc (Or.inr (inv_mem_inv.mpr hc')))

/-- Frames at thickness K for all relevant trajectories, plus hidden implies shadow. -/
structure Torch (l : S.Scope p) (B : ℝ) (n a : ℕ) (A c : ℝ)
    (D : Set (AutoSpace S.n F)) (U : Set l.J) (K : ℝ) : Prop where
  pos : 0 < K
  lit : Lit l B n a D K A
  shadow {q : l.Quake} {s} {x y : q.Site s}
    (tx : x.plate.Thick n) (ty : y.plate.Thick n) (hx : x.label ∈ D) (hy : y.label ∈ D)
    {σ : ℝ} (hs : 0 < σ) (hK : K * σ ≤ 1)
    {t : S.clock.Color} {v} (ht : ‖t‖ ≤ B)
    (h : x.Hidden y (S.dial t v) a (100 * K) σ) :
    Shadow U (c * σ / K) x y

theorem torch (l : S.Scope p) (hr : S.UniformRoof) (B : ℝ) (n : ℕ) :
    ∃ a : ℕ, ∃ A ≥ 1, ∃ c > 0,
      ∃ U, 1 ∈ U ∧ IsCompact U ∧ ∀ D, IsCompact D →
        ∀ᶠ K in atTop, l.Torch B n a A c D U K := by
  obtain ⟨a, ha⟩ := spotlight l B n
  obtain ⟨A, hA, hp⟩ := ha a le_rfl
  obtain ⟨c, hc, hg⟩ := l.detection.hidden
  obtain ⟨L, hL, hl⟩ := hr
  obtain ⟨U, hU, C, _, e, hw⟩ := hg n a B L hL
  refine ⟨a, A, hA, c/100, by positivity, insert 1 U, mem_insert _ _, hU.insert _, fun D hD ↦ ?_⟩
  obtain ⟨M, hM⟩ := hp D hD
  obtain ⟨H, hH, hs⟩ := hl D hD
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0,
    eventually_ge_atTop (C * H ^ e)] with K hMK hK hc
  refine ⟨hK, hM _ hMK, ?_⟩
  intro q s x y tx ty hx hy σ hp hσ t v ht h
  obtain ⟨w, hz, hc, hw⟩ := hw hH (by linarith) hp
    ((mul_le_mul_of_nonneg_right hc hp.le).trans hσ) (hs hx) (hs hy) tx ty ht h
  rw [show c/100 * σ/K = c * σ/(100 * K) by ring]
  exact ⟨w, Or.inr hw, hc, hz⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
