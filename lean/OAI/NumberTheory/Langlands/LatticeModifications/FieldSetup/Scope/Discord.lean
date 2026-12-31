module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.Spotlight
public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
public import OAI.NumberTheory.Langlands.Fr.Mismatch
import OAI.NumberTheory.Langlands.Fr.Shell
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-!
# Discordance with common markings
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Traj Rates Filter _root_.Topology Quake Quake.Site Compression EN ArithmeticIntersections.Meters

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {s : Bool}

private theorem backdrop_eq {x y : q.Site s} (h : x.Common y) (a : ℕ) (d : S.Dial)
    (b : Option S.clock.Aux) : x.backdrop a d b = y.backdrop a d b := by
  have he : (x.traj d b).Λ = (y.traj d b).Λ := h.period d b 0
  rw [backdrop, backdrop, he, h.rung, h.rung]

theorem pair_frame {a n K A B D} (h : Lit l B n a D K A)
    {x y : q.Site s} (hc : x.Common y) (hx : x.label ∈ D)
    (tx : x.plate.Thick n) (ty : y.plate.Thick n)
    {t} (ht : Ordered p q.shape s t) (ht' : ‖t‖ ≤ B) (v) (b : Option S.clock.Aux) (j : ℝ) :
    let d := S.dial t v
    ∃ E : Env p (S.Idx b), E.Thick K ∧ ∃ e > 0,
      E.Bounds (x.path d b j) e ∧ E.Bounds (y.path d b j) e := by
  intro d
  obtain ⟨e, he⟩ := h x tx hx t ht ht' v b j
  obtain ⟨f, hf⟩ := h y ty (hc.1 ▸ hx) t ht ht' v b j
  refine ⟨x.backdrop a d b, he.thick, min e f, lt_min he.pos hf.pos, ?_, ?_⟩
  · exact ⟨he.bounds.eq, he.bounds.bounds.mono (min_le_left ..)⟩
  · rw [backdrop_eq hc]
    exact ⟨hf.bounds.eq, hf.bounds.bounds.mono (min_le_right ..)⟩

variable [Fr.API p.val] [Digit.ShellAPI]

private theorem fits {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Env p ι} {M : ℝ → Fr p.val ι} {t : ℝ} (ht : 0 ≤ t)
    (h : Fr.Bounds E.g E.b M t) :
    E.Fits (fun _ ↦ Fr.rat E.g) (fun _ ↦ Fr.rat E.b) t (E.path M t) := by
  have h' := h.lower.trans h.upper
  have hg : Fr.Bounds E.g E.b (fun _ ↦ Fr.rat E.g) t :=
    ⟨.const _, h.le, h', .refl _⟩
  have hb : Fr.Bounds E.g E.b (fun _ ↦ Fr.rat E.b) t :=
    ⟨.const _, h.le, .refl _, h'⟩
  exact ⟨ht, h.path_window ht, hg, hb,
    h.upper.path_gap h hg ht, h.lower.path_gap hb h ht⟩


theorem discord [PlayedAPI] {x y : q.Site s} {m : Micro} {K : ℝ} {d : S.Dial}
    {b : Option S.clock.Aux} {j : ℝ}
    {E : Env p (S.Idx b)} (hE : E.Thick K) {e : ℝ} (he : 0 < e)
    (hx : E.Bounds (x.path d b j) e) (hy : E.Bounds (y.path d b j) e)
    {H : Geo finiteKit} {M : Lab finiteKit} {P : PhysicalModel p H} {w : ℝ}
    {z : Msg (S.Idx b) Unit M} (hw : 0 ≤ w) (hP : Player P w)
    (h : ShellLaws m K P w z) :
    let X := x.path d b j
    let Y := y.path d b j
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ 2 * (x.mismatch y d b j - m.soot) * w ≤
        dist (played P z X.Λ X.M t) (played P z Y.Λ Y.M t) ^ 2 := by
  intro X Y
  filter_upwards [Fr.eventually_mismatch he hx.bounds hy.bounds, Ioc_mem_nhdsGT he] with t hm ht
  have hxt : E.Bounds X t := ⟨hx.eq, hx.bounds.mono ht.2⟩
  have hyt : E.Bounds Y t := ⟨hy.eq, hy.bounds.mono ht.2⟩
  rw [hxt.played_eq hP h.ripe.valid ht.1.le, hyt.played_eq hP h.ripe.valid ht.1.le]
  have fx := fits ht.1.le hxt.bounds
  have fy := fits ht.1.le hyt.bounds
  have hq := (abs_le.mp <| h.fit_pair
    ⟨E, ⟨rfl, le_rfl, le_rfl⟩, hE, t, ht.1, fx.lo_bounds, fx.hi_bounds⟩ fx fy).1
  rw [sub_self, max_self] at hq
  change t ^ 2 * x.mismatch y d b j ≤ E.geom.dSq (E.path X.M t) (E.path Y.M t) at hm
  linarith [mul_le_mul_of_nonneg_right hm hw]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

@[expose] section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Filter Traj Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

/-- Common thick frames after any of a compact collection of window shifts. -/
def Backlit (l : S.Scope p) (B : ℝ) (n : ℕ) (D : Set (MGL.AutoSpace S.n F))
    (U : Set l.J) (K : ℝ) : Prop :=
  ∀ {q : l.Quake} {s} {x y : q.Site s}, x.plate.Thick n → y.plate.Thick n →
    y.label ∈ D → ∀ w : l.Window, w.2.1 ∈ U → (x.window w).Common y →
    ∀ t, Ordered p q.shape s t → ‖t‖ ≤ B → ∀ v b j,
      ∃ E : Env p (S.Idx b), E.Thick K ∧ ∃ e > 0,
        E.Bounds ((x.window w).path (S.dial t v) b j) e ∧
        E.Bounds (y.path (S.dial t v) b j) e

theorem backlit [HaveTrajectory] (l : S.Scope p) (B : ℝ) (n : ℕ)
    {D} (hD : IsCompact D) {U} (hU : IsCompact U) :
    ∀ᶠ K in atTop, l.Backlit B n D U K := by
  obtain ⟨k, hk⟩ := l.detection.thick hU
  obtain ⟨r, hr⟩ := Site.spotlight l B (n + k)
  obtain ⟨_, _, hA⟩ := hr r le_rfl
  obtain ⟨K₀, h⟩ := hA D hD
  filter_upwards [eventually_ge_atTop K₀] with K hK q s x y tx ty hy w hw hc t ht ht'
  exact fun v b j ↦ pair_frame (h _ hK) hc (hc.1.symm ▸ hy) (hk x w hw tx) (ty.mono (by omega))
    ht ht' v b j

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

end
