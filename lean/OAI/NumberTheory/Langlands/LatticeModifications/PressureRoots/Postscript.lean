module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column
import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.Comparison
import Mathlib.Tactic.Module

/-!
# Assay energy from rank

Integrate displacement rank, along the lines of
`Ward.Upper.Energy`. This time directly in terms of the assay,
so we can apply as-is to the more general admissibility hypotheses,
and only need to thread rank bounds through model refinements.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open AG Wall Filter

/-- Patch inequalities across a given finite set of breakpoints. -/
private lemma patch (F : ℝ → ℝ) (t : Finset ℝ) {a b : ℝ} (ab : a < b)
    (step : ∀ x y, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ t, x < z → y ≤ z) → F x ≤ F y) : F a ≤ F b := by
  induction t using Finset.induction generalizing a b with
  | empty => exact step a b le_rfl ab le_rfl (by simp)
  | @insert z t _ ih =>
    have piece {l r} (lr : l < r) (hl : a ≤ l) (hr : r ≤ b) (bound : z ≤ l ∨ r ≤ z) :
        F l ≤ F r := by
      refine ih lr fun x y h₁ h₂ h₃ no => step _ _ (hl.trans h₁) h₂ (h₃.trans hr) ?_
      intro v hv vx
      rcases Finset.mem_insert.mp hv with rfl | in_t
      · exact h₃.trans (bound.resolve_left (h₁.trans_lt vx).not_ge)
      · exact no _ in_t vx
    by_cases bound : z ≤ a ∨ b ≤ z
    · exact piece ab le_rfl le_rfl bound
    push Not at bound
    exact (piece bound.1 le_rfl bound.2.le (.inr le_rfl)).trans
      (piece bound.2 bound.1.le le_rfl (.inl le_rfl))

variable {I : Type} {Y : I → Type} {Ω : Type} [MeasurableSpace Ω]
  {a : Assay Y Ω} {q : Filter I} {r : I → Reading Ω}

public lemma Assay.integrate {ι : Type} [Fintype ι] {d m : ι → ℝ} {b c : Price Y}
    (rank : ∀ u, 0 ≤ u → a.Rank q r b c u (∑ i, if u < d i then m i else 0))
    (bd : ∃ K, ∀ x, b x - c x ≤ K) :
    a.difference q r b c 0 ≤ ∑ i, max (d i) 0 * m i := by
  obtain ⟨t, ht⟩ := bd
  have zero {u} (hu : t ≤ u) : a.difference q r b c u = 0 := by
    unfold difference
    exact sub_eq_zero.mpr (congrArg _ (funext fun x =>
      max_eq_left (by linarith only [ht x,hu])))
  obtain ⟨v,hv⟩ := (Set.finite_range d).bddAbove
  let D := a.difference q r b c
  let G u := ∑ i, max (d i - u) 0 * m i
  suffices z : D 0 ≤ G 0 by simpa only [G,sub_zero] using z
  let w := max 1 (max t v)
  have tail : D w - G w = 0 := by
    have hv' i : d i ≤ v := hv (Set.mem_range_self i)
    have : G w = 0 := Finset.sum_eq_zero fun i _ => by
      rw [max_eq_right (sub_nonpos.mpr ((hv' i).trans
        ((le_max_right _ _).trans (le_max_right _ _)))), zero_mul]
    rw [this, sub_zero]
    exact zero ((le_max_left _ _).trans (le_max_right _ _))
  apply sub_nonpos.mp
  refine le_trans ?_ tail.le
  refine patch (fun u => D u - G u) (Finset.univ.image d) (by unfold w; positivity) ?_
  intro x y hx xy _ step
  suffices D x - D y ≤ G x - G y by linarith only [this]
  have h := (rank x hx).2 (y-x) (by linarith)
  simp only [show -x-(y-x) = -y by ring, neg_neg] at h
  refine h.trans_eq ?_
  unfold G
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · have : y ≤ d i := step _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi
    rw [max_eq_left (sub_nonneg.mpr hi.le), max_eq_left (sub_nonneg.mpr this)]
    ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp

private lemma switch (b c : Price Y) :
    a.difference q r b c 0 =
      a.difference q r c b 0 + (a.pressure q r b - a.pressure q r c) := by
  unfold Assay.difference
  rw [show Assay.mixed b c 0 = Assay.mixed c b 0 from
    funext fun _ => by simp [Assay.mixed, max_comm]]
  ring

namespace Column

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig}
local notation "Ht" => VDivR X.farm.param


private lemma narrow {b : VDivR X.farm.param} {J} (hw : OpenWall X b J) (s t : ℝ)
    (hs : 0 < s) (ht : 0 ≤ t) :
    OpenWall X (s • b - t • VDivR.scalar _) J := by
  induction hw with
  | seen test =>
      refine .seen fun v hv => test v ?_
      rw [map_sub, map_smul, map_smul, Parameter.Touch.eval_scalar,
        smul_eq_mul, smul_eq_mul, mul_one, sub_pos] at hv
      exact pos_of_mul_pos_right (ht.trans_lt hv) hs.le
  | pull a _ ih =>
      refine .pull a ?_
      rwa [map_sub, map_smul, map_smul, a.scalar]
  | approx M ok _ ih =>
      exact .approx M ok ih

public structure Report (c : Column X) (a : Assay Y Ω) (q : Filter I)
    (r : I → Reading Ω) (b : Ht → Price Y) : Prop where
  honest : c.C.Honest
  sign : 0 ≤ c.σ
  bounded (h) : ∃ K, ∀ x, |b h x| ≤ K
  nonneg (h g) : 0 ≤ a.difference q r (b h) (b g) 0
  relative (h g) : a.Relative q r (b h) (b g)
  rank (h g) (u) : 0 ≤ u → OpenWall X (trigger X h g u) (c.polar h) →
    a.Rank q r (b h) (b g) u (c.bill h g u)

namespace Report
variable {c : Column X} {b : VDivR X.farm.param → Price Y} (ok : Report c a q r b)
include ok

public lemma gap (h g : Ht) (hw : OpenWall X (h-g) (c.polar h)) :
    a.difference q r (b h) (b g) 0 ≤ ∑ i, max (c.level (h-g) i) 0 * c.mass h i := by
  refine Assay.integrate (d := c.level (h-g)) (m := c.mass h) ?_ ?_
  · intro u hu
    apply ok.rank h g u hu
    rw [trigger, sub_right_comm]
    simpa only [one_smul] using narrow hw 1 (u / A.depth) zero_lt_one
      (div_nonneg hu A.positive.le)
  obtain ⟨k,hk⟩ := ok.bounded h
  obtain ⟨l,hl⟩ := ok.bounded g
  exact ⟨k+l, fun x => by linarith only [(abs_le.mp (hk x)).2, (abs_le.mp (hl x)).1]⟩

private lemma endpoint (h g) (order : ∀ i, c.level g i ≤ c.level h i)
    (hw : OpenWall X (h-g) (c.polar h)) :
    a.pressure q r (b h) - a.pressure q r (b g) ≤
      ∑ i, c.level (h-g) i * c.mass h i := by
  have le := ok.gap h g hw
  rw [switch] at le
  refine ((le_add_of_nonneg_left (ok.nonneg ..)).trans le).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_left]
  rw [level_sub]
  exact sub_nonneg.mpr (order _)

public theorem story : c.Story a q r b where
  relative := ok.relative
  rank := ok.rank
  comparison h g order reverse hw := by
    have rev : a.difference q r (b g) (b h) 0 = 0 := by
      refine le_antisymm ((ok.gap g h reverse).trans_eq ?_) (ok.nonneg ..)
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [level_sub, max_eq_right (sub_nonpos.mpr (order i)), zero_mul]
    refine ⟨?_, rev, by rw [switch, rev, zero_add]⟩
    have hs := ok.honest.scale ok.sign
    rw [increase, ← Farm.Crop.scale_delta, ← hs.sheet_energy]
    let k (s : ℝ) := g + s • (h-g)
    refine (hs.sheet A.depth).le_energy_of_bounds
      (f := fun x => (c.L,x)) (p := fun x => a.pressure q r (b x))
      (R := fun x y => (∃ s t, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ x = k s ∧ y = k t) ∧
        ∀ i, c.level x i ≤ c.level y i)
      ?_ ?_ ⟨⟨0,1, le_rfl, zero_lt_one, le_rfl,
        by simp [k], by unfold k; module⟩, order⟩
      (by simp [hs.sheet_vert])
    · rintro x y ⟨⟨s,t,hs₀,hst,ht₁,hx,hy⟩,le⟩
      let z := (1/2 : ℝ) • (x+y)
      have hz : z = k ((s+t)/2) := by unfold z; rw [hx,hy]; unfold k; module
      have mid i : c.level z i = (c.level x i + c.level y i)/2 := by
        simp only [z,level,map_smul,map_add,smul_eq_mul]; ring
      refine ⟨z, ⟨⟨_,_,hs₀,?_,?_,hx,hz⟩, fun i => by rw [mid]; linarith only [le i]⟩,
        ⟨⟨_,_,?_,?_,ht₁,hz,hy⟩, fun i => by rw [mid]; linarith only [le i]⟩, Prod.ext ?_ rfl⟩
      · linarith only [hst]
      · linarith only [hst,ht₁]
      · linarith only [hs₀,hst]
      · linarith only [hst]
      · change c.L = (1/2 : ℝ) • (c.L+c.L)
        module
    · rintro x y ⟨⟨s,t,hs₀,hst,ht₁,rfl,rfl⟩,le⟩
      have here : OpenWall X (k t - k s) (c.polar (k t)) := by
        rw [show k t - k s = (t-s) • (h-g) by unfold k; module]
        simpa only [zero_smul,sub_zero] using narrow
          (hw t ⟨hs₀.trans_lt hst,ht₁⟩) (t-s) 0 (sub_pos.mpr hst) le_rfl
      refine (ok.endpoint _ _ le here).trans_eq ?_
      unfold Worksheet.pay
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [← Worksheet.charge, hs.sheet_charge, Farm.Crop.scale_load]
      rfl

end Report
end Column
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
