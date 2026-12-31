module

public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till

/-!
# Choosing hierarchy and canvas spacings

The index-depth hierarchy can be chosen separately, before fixing
the number of chunks. Rational prices suffice throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Insertion Filter Topology

/-- Obtain a cash scale subject to any requirements near zero from above. -/
lemma Till.exists_cash_scale {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, P x) :
    ∃ x : ℝ, 0 < x ∧ Cash x ∧ P x := by
  obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨q, hq, hqb⟩ := exists_rat_btwn (show 0 < b from hb)
  exact ⟨q, hq, Cash.cast q, hI ⟨hq, hqb⟩⟩

structure Weft (V I : Type*) where
  T : V → I → ℝ
  ε : ℝ

variable {X B V I : Type*} [LinearOrder I]

structure Weft.Works (g : Weft V I) (w : Bean X B I) (P spread bound : ℝ) : Prop where
  trial : ∀ᶠ u in 𝓝[>] 0, w.Trial g.T g.ε P u
  pos : 0 < g.ε
  cash (v i) : Till.Cash (g.T v i)
  upper (v i) : g.T v i ≤ bound
  drop (v v') {i j} : i < j → spread * g.T v' j ≤ g.T v i

lemma Weft.Works.hier {g : Weft V I} {w : Bean X B I} {P spread bound : ℝ}
    (h : g.Works w P spread bound) : Hierarchy g.T g.ε w.K := by
  obtain ⟨_, t⟩ := h.trial.exists
  exact t.hier

lemma Weft.eventually_le {f : ℝ → ℝ} {a : ℝ} (h : f 0 < a)
    (hf : Continuous f := by fun_prop) :
    ∀ᶠ x in 𝓝[>] 0, f x ≤ a :=
  hf.continuousWithinAt (ge_mem_nhds h)

lemma Weft.scales (I : Type*) [Finite I] [LinearOrder I] {P : ℝ → Prop} {R : ℝ → ℝ → Prop}
    (hP : ∀ᶠ x in 𝓝[>] 0, P x) (hR : ∀ x, 0 < x → ∀ᶠ y in 𝓝[>] 0, R x y) :
    ∃ t : I → ℝ, (∀ i, 0 < t i) ∧ (∀ i, Till.Cash (t i)) ∧ (∀ i, P (t i)) ∧
      (∀ i j, i < j → R (t i) (t j)) := by
  let Y := {y // 0 < y ∧ Till.Cash y ∧ P y}
  have step (j : I) (s : ∀ i : I, i < j → Y) :
      ∃ y : Y, ∀ i h, R (s i h).1 y.1 := by
    have : ∀ᶠ y in 𝓝[>] 0, ∀ i h, R (s i h).1 y := by
      simp only [eventually_all]
      exact fun i h => hR _ (s i h).2.1
    obtain ⟨y,hp,hc,h,e⟩ := Till.exists_cash_scale (hP.and this)
    exact ⟨⟨y,hp,hc,h⟩, e⟩
  choose f hf using step
  let t (i : I) : Y := wellFounded_lt.fix f i
  refine ⟨fun i => (t i).1, fun i => (t i).2.1, fun i => (t i).2.2.1, fun i => (t i).2.2.2,
    fun i j hij => ?_⟩
  dsimp only
  rw [show t j = _ from wellFounded_lt.fix_eq f j]
  exact hf j (fun i _ => t i) i hij

theorem Bean.warp_weft (w : Bean X B I) (V : Type*) [Finite V] [Finite I]
    (hK : 1 ≤ w.K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : ℝ, w.K ^ 2 < P → ∀ spread bound : ℝ, 0 < bound →
      ∀ tax : ℝ → ℝ, (∀ x, 0 < x → 0 < tax x) → ∃ g : Weft V I,
        g.Works w P spread bound ∧ (∀ v v' i, g.T v i ≤ C * g.T v' i) ∧
        (∀ v v' i j, i < j → g.T v' j ≤ tax (g.T v i)) := by
  let := Fintype.ofFinite V
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨t,ht,hc,_,hg⟩ := Weft.scales V (P := fun _ => True)
    (R := fun x y => (2*w.K+1)*y ≤ x) (Eventually.of_forall fun _ => trivial)
    (fun _ hx => Weft.eventually_le (by simpa))
  have : ∀ᶠ C in atTop, ∀ v v', t v ≤ C * t v' := by
    simp only [eventually_all]
    intro v v'
    filter_upwards [eventually_ge_atTop (t v / t v')] with C h
    exact (div_le_iff₀ (ht v')).mp h
  obtain ⟨C,hC,hbound⟩ := ((eventually_ge_atTop 1).and this).exists
  refine ⟨C,hC,?_⟩
  intro P hP spread b hb tax pos
  let A := max (max 4 (2*w.K*P)) spread

  have rel (x : ℝ) (hx : 0 < x) : ∀ᶠ y in 𝓝[>] 0, ∀ v v',
      A * (t v' * y) ≤ t v * x ∧ t v' * y ≤ tax (t v * x) := by
    simp only [eventually_all, eventually_and]
    exact fun v _ => ⟨Weft.eventually_le (by simpa using mul_pos (ht v) hx),
      Weft.eventually_le (by simpa using pos _ (mul_pos (ht v) hx))⟩
  obtain ⟨s,hs,hsc,hb,hl⟩ := Weft.scales I (P := fun x => ∀ v, t v * x ≤ b)
    (eventually_all.mpr fun _ => Weft.eventually_le (by simpa)) rel
  let T (v : V) (i : I) := t v * s i
  have hT v i : 0 < T v i := mul_pos (ht v) (hs i)
  have drop {x} (h : x ≤ A) (v v' : V) {i j : I} (hij : i < j) : x * T v' j ≤ T v i :=
    le_trans (mul_le_mul_of_nonneg_right h (hT _ _).le) (hl _ _ hij _ _).1
  have gap (i : I) {v v' : V} (h : v < v') : 2*w.K*T v' i < T v i := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_one _) (hT _ _))
    unfold T
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg _ _ h) (hs i).le
  obtain ⟨ε, hε, _, large⟩ := Till.exists_cash_scale (P := fun ε => ∀ v i, 4*ε ≤ T v i) <|
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
    Weft.eventually_le (by simpa using hT _ _)

  have cmp (v v' : V) (i : I) : T v i ≤ C * T v' i := by
    unfold T
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound _ _) (hs i).le
  refine ⟨⟨T, ε⟩,
    ⟨?_, hε, fun v i => (hc v).mul (hsc i), fun v i => hb i v, drop (le_max_right ..)⟩,
    cmp, fun _ _ _ _ h => (hl _ _ h _ _).2⟩
  have hs : ∀ᶠ u in 𝓝[>] 0, ∀ v i, w.K * (P * T v i * u) ≤ 1 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => Weft.eventually_le (by simp)
  filter_upwards [hs, self_mem_nhdsWithin] with u hs hu
  refine ⟨⟨hK, hε.le, hT, large,
      fun v => drop (le_trans (le_max_left ..) (le_max_left ..)) v v, fun h i => ?_⟩,
    hu, hP, hs, fun v v' _ _ =>
      drop (le_trans (le_max_right ..) (le_max_left ..)) v v'⟩
  rcases lt_or_gt_of_ne h with e|e
  · exact Or.inr (gap i e)
  · exact Or.inl (gap i e)

theorem Bean.choose_weft (w : Bean X B I) (V : Type*) [Finite V] [Finite I]
    (hK : 1 ≤ w.K) {P bound : ℝ} (hP : w.K ^ 2 < P) (spread : ℝ) (hb : 0 < bound) :
    ∃ g : Weft V I, g.Works w P spread bound := by
  obtain ⟨_,_,h⟩ := w.warp_weft V hK
  obtain ⟨g,hg,_⟩ := h P hP spread bound hb id (fun _ => id)
  exact ⟨g,hg⟩

variable {C : Type*}

def Weft.canvas (g : Weft V I) (J : Type*) (label : C ≃ V × I) (d : ℕ)
    (σ δ τ : ℝ) : Canvas J C V I :=
  { label := label, T := g.T, d := d, ε := g.ε, τ := τ, σ := σ, δ := δ }

omit [LinearOrder I] in
lemma Weft.cut {g : Weft V I} (hg : 0 < g.ε) (J : Type*) [Fintype J] [Fintype C]
    (label : C ≃ V × I) (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ τ : ℝ, (g.canvas J label d σ δ τ).Small ∧ Till.Cash δ ∧ 0 < τ := by
  obtain ⟨δ, hδ, hc, he⟩ := Till.exists_cash_scale
    (P := fun δ => δ * (Fintype.card J * Fintype.card C) + δ/4 ≤ σ*g.ε)
    (Weft.eventually_le (by simpa using mul_pos hσ hg))
  have hτ : 0 < δ/4 := by positivity
  exact ⟨δ, δ/4, ⟨hσ, hτ.le, show 2*(δ/4) < δ by linarith, he⟩, hc, hτ⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
