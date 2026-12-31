module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tray
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Snow
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Lit films can mimic the intended trajectory
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland

open Engine Rates Real Digit Filter Matrix
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    {p : Nat.Primes} {l : S.Scope p} {G : Garland a ss ι}

private lemma near_one {n : Type} [Fintype n] [DecidableEq n] {g : GL n ℝ}
    (h : ‖g.val - 1‖ ≤ 1/2) : ‖g.val‖ ≤ 2 ∧ ‖(g⁻¹).val‖ ≤ 2 := by
  have one : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    cases isEmpty_or_nonempty n
    · rw [Subsingleton.elim (1 : Matrix n n ℝ) 0]
      simp
    · exact norm_one.le
  constructor
  · linarith [norm_sub_norm_le g.val 1]
  have t := (norm_mul_le (g⁻¹).val _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [mul_sub, Units.inv_mul, mul_one, norm_sub_rev] at t
  linarith [norm_sub_norm_le (g⁻¹).val 1]


@[expose] def Dawn (G : Garland a ss ι) (l : S.Scope p) (F₀ : S.Metar) (s R ε : ℝ) : Prop :=
  ∀ u > 0, pot s 0.020 * u ≤ logP p →
  ∀ i (X : l.Plate a (G.side i)), X.Weather F₀ s u →
    ∀ v b j, j ≤ R → ∀ y, X.Shines s u ε (G.color i) v b j y →
      ∀ n : ℕ, n ≤ s^(0.25:ℝ) →
      (y.Sane ∧ y.Bounded (body s)) ∧
      Mimic (Ink.resolution s n / pot s 0.004) (depth s u) y
        (X.path (S.dial (G.color i) v) b j) 1000

lemma dawn [Finite ι] (hg : G.Good p) (hk : l.Kinematics)
    {F₀ : S.Metar} {s R B} (snow : l.Snow F₀ B s R)
    (hB : ∀ i, ‖G.color i‖ + 1 ≤ B)
    (body : 2 * pot s 0.040 ≤ Rates.body s) :
    ∃ ε > 0, G.Dawn l F₀ s R ε := by
  -- Common tolerance through levels.
  obtain ⟨z,hz,zh⟩ : ∃ z > (0:ℝ), ∀ n : Fin (⌊s^(0.25:ℝ)⌋₊ + 1),
      z ≤ Ink.resolution s n / pot s 0.004 := by
    have h : ∀ᶠ z : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ n : Fin (⌊s^(0.25:ℝ)⌋₊ + 1),
        z ≤ Ink.resolution s n / pot s 0.004 :=
      eventually_all.mpr fun _ => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
    exact (eventually_mem_nhdsWithin.and h).exists

  obtain ⟨δ,hδ,clock⟩ := hk.clock B hz
  have keep : ∀ᶠ ε in nhds (0:ℝ), ∀ i t, dist t (G.color i) < ε →
      Ordered p a (G.side i) t := by
    refine eventually_all.mpr (fun i => ?_)
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp ((hg.ordered i).1.eventually.and
      (hg.ordered i).2.eventually)
    filter_upwards [ge_mem_nhds hr] with ε h t ht
    exact sub (Metric.mem_ball.mpr (ht.trans_le h))
  obtain ⟨ε, εpos, εz, εδ, εhalf, k⟩ :=
    (eventually_mem_nhdsWithin.and (Eventually.filter_mono nhdsWithin_le_nhds
      ((eventually_le_nhds hz).and ((eventually_le_nhds hδ).and
      ((eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)).and keep)))) :
      ∀ᶠ _ in nhdsWithin (0 : ℝ) (Set.Ioi 0), _).exists
  refine ⟨ε, εpos, ?_⟩
  rintro u hu hd i X hw v b j hj y ⟨hy,t,g,see,ht,hg'⟩ n hn
  have pair := near_one (hg'.le.trans εhalf)
  have small : ‖t‖ ≤ B := by
    linarith [hB i, norm_sub_norm_le t (G.color i), dist_eq_norm_sub t (G.color i)]
  have c := clock hw.realized v (hk.sorted
    (subset_closure (k i t ht)) v).toReady
    (hk.sorted (subset_closure (hg.ordered i)) v).toReady small (ht.trans_le εδ) b j
  have toll := zh ⟨n, Nat.lt_add_one_of_le (Nat.le_floor hn)⟩
  refine ⟨⟨hy, ?_⟩, .mono (.chain (.symm (.see see (hg'.le.trans (εz.trans toll))))
    (.change c toll) (hk.step ..)) (by decide)⟩
  obtain ⟨m,h⟩ := snow
  obtain ⟨g1,g2,bnd⟩ := h u hu hd X hw t small v b
  exact (see.bounded (by unfold depth; positivity) hy.step pair.1 pair.2
    ⟨_, by unfold depth; positivity, _, _, bnd j hj,g1,g2⟩).mono body

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland
