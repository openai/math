module

public import OAI.NumberTheory.RankCircuits.Sharp.LP

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real Filter
variable {R : Region} {C M p X K x d g : ℝ}

lemma Reach.mono {x' d' : ℝ} (r : Reach R x d) (hx : x ≤ x') (hd : d ≤ d') :
    Reach R x' d' := by
  refine Frequently.mono r ?_
  rintro w ⟨u, hu, h, hh, hx0, hd0⟩
  exact ⟨u, hu, h, hh, hx0.trans hx, hd0.trans hd⟩

lemma Reach.lower (r : Reach R x d) (seed : Seed R X K) : -1 ≤ d := by
  obtain ⟨w, ⟨u, hu, h, hh, -, hd⟩, L, hL⟩ := (Frequently.and_eventually r seed).exists
  obtain ⟨_, high⟩ := hL.high
  exact ((high u hu).1 h hh).2.trans hd

lemma Reach.hard {c : ℝ → ℝ} (r : Reach R x d) (law : Hard R M C c)
    (hC : 1 ≤ C) (hg : C ≤ g) (hd : 0 ≤ d) :
    Reach R (x + C*g^4*(d + exp (-g) + M⁻¹) + c g) (exp (-g)) := by
  apply frequently_atTop.2
  intro W
  obtain ⟨w, hw, ⟨u, hu, h, hh, hx, hd0⟩, step⟩ :=
    frequently_atTop.1 (Frequently.and_eventually r (law g hg)) W
  obtain ⟨w', hw', h', hh', hd', hx'⟩ := step u hu h hh
  refine ⟨w', hw.trans hw', u, hu, h', hh', hx'.trans ?_, hd'⟩
  gcongr
  exact max_le hd hd0

lemma Reach.soft (r : Reach R x d) (law : Soft R p C) (hC : 1 ≤ C) (hg : C ≤ g) :
    Reach R (x + exp (-g)*(2+d)) (C*g) := by
  apply frequently_atTop.2
  intro W
  obtain ⟨w, ⟨u, hu, h, hh, hx, hd⟩, step⟩ :=
    (Frequently.and_eventually r (law g hg W)).exists
  obtain ⟨w', hw', h', hh', _, _, _, _, t, _, ht, _, hd', hx', _⟩ := step u hu h hh
  refine ⟨w', hw', u, hu, h', hh', hx'.trans ?_, hd'⟩
  have : exp (-g) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  gcongr 2
  linarith only [hd,ht,this]

lemma Reach.split (z : ℝ) (r : Reach R x d) (law : Soft R p C)
    (hC : 1 ≤ C) (hg : C ≤ g) :
    Reach R (x + exp (-g)*(2+d)) (d - z + exp (-g)) ∨
    Reach R (x + C*p*g) (z + exp (-g)) := by
  refine or_iff_not_imp_right.mpr fun hn => frequently_atTop.2 fun W => ?_
  obtain ⟨W', bad⟩ := eventually_atTop.1 (not_frequently.mp hn)
  obtain ⟨w, ⟨u, hu, h, hh, hx, hd⟩, step⟩ :=
    (Frequently.and_eventually r (law g hg (max W W'))).exists
  obtain ⟨w', hw', h', hh', w'', hw'', h'', hh'', t, _, ht, hd', _, hx', hd'', hx''⟩ :=
    step u hu h hh
  rcases le_total t z with hz|hz
  · exact (bad w'' ((le_max_right ..).trans hw'')
      ⟨u, hu, h'', hh'', hx''.trans (by gcongr), hd''.trans (by gcongr)⟩).elim
  refine ⟨w', (le_max_left ..).trans hw', u, hu, h', hh', hx'.trans ?_, hd'.trans (by gcongr)⟩
  have : exp (-g) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  gcongr 2
  linarith only [hd,ht,this]

/-- Large enough for uniform exponential estimates. -/
structure Large (C y : ℝ) : Prop where
  ci : 1 ≤ C
  cy : C ≤ y
  ten : 10 ≤ y
  rate : y^20 ≤ exp y

lemma large_eventually (hC : 1 ≤ C) : ∀ᶠ y in atTop, Large C y := by
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 10,
    (tendsto_exp_div_pow_atTop 20).eventually (eventually_ge_atTop 1)] with y hy h10 hrate
  exact ⟨hC, hy, h10, (one_le_div (by positivity : 0 < y^20)).mp hrate⟩
