module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Paint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Gauze
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# A choir of sensor outputs

Aggregation over pairwise-apart passive ports. Compare the sum
of trimmed signals, in a joint realizing grid, with the tag
combining a collection of reference tags. Squared error is at most
the sum of squared errors. (It would be equal by product laws; here we
only need the upper bound which uses superadditivity of pairings.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

variable {S : Static}

section Pair
variable {A B : Alphabet} (x x' : S.Flag A) (y y' : S.Flag B)

private theorem adjoin_mean :
    (S.screen.adjoin x y).mean = x.mean + y.mean := by
  have hr : S.screen.rank = 1 := S.rank_eq
  simpa only [Rack.rk_top, hr, Static.rank_eq, one_mul] using!
    (S.screen.registers (Port.apart A B)).mean_tensor x.l2.l1 y.l2.l1

private theorem apart_pairing :
    pairing (S.run (.left A B) x) (S.run (.right A B) y) = x.mean * y.mean := by
  rw [Score2.pairing_eq]
  exact (S.screen.registers (Port.apart A B)).pair_left_right x y

private theorem adjoin_err (mx : x.mean = 0) (mx' : x'.mean = 0) :
    dist (S.screen.adjoin x y) (S.screen.adjoin x' y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  let a := S.run (.left A B) x
  let a' := S.run (.left A B) x'
  let b := S.run (.right A B) y
  let b' := S.run (.right A B) y'

  rw [← S.dist_run (.left A B) x x', ← S.dist_run (.right A B) y y']
  change dist (a + b) (a' + b') ^ 2 ≤ dist a a' ^ 2 + dist b b' ^ 2
  rw [dist_sq_eq, dist_sq_eq a a', dist_sq_eq b b']
  simp only [← pairing_self, ← Score2.coneAdd_eq, pairing_coneAdd_self]
  have h := pairing_coneAdd_ge a b (coneAdd a' b')
  rw [pairing_comm a, pairing_comm b] at h
  have h₁ := pairing_coneAdd_ge a' b' a
  have h₂ := pairing_coneAdd_ge a' b' b
  rw [pairing_comm a', pairing_comm b'] at h₁
  rw [pairing_comm b'] at h₂
  simp only [a, a', b, b', apart_pairing, mx, mx', zero_mul] at *
  linarith

private theorem adjoin_tag {C : Climate S} (hc : C.Valid) {U V : Alphabet}
    (p : Port U A) (q : Port V B) (t : ℝ) :
    C.tag (p.prod q) t = S.screen.adjoin (C.tag p t) (C.tag q t) := by
  rw [Climate.tag, hc.thermal_prod, Rack.run_add, ← C.tag_trans, ← C.tag_trans,
    Port.left_prod, Port.right_prod, C.tag_trans, C.tag_trans]
  rfl

private theorem pair_apart {D K : Alphabet}
    {p : Port A D} {q : Port B D} (h : p.Apart q) {k : Port K D}
    (hp : p.Apart k) (hq : q.Apart k) : h.pair.Apart k := by
  intro
  intros
  rw [Port.Apart.put_pair, Port.Apart.put_pair, hq, hp]

end Pair

variable {I : Type} {A B : Alphabet}

private def val (r : ℝ) (i : I) (ω : I → ℝ) : ℝ :=
  max (-r) (min (ω i) r)

private def total (r : ℝ) (s : Finset I) (ω : I → ℝ) : ℝ :=
  ∑ i ∈ s, val r i ω

private theorem mono_val (r : ℝ) (i : I) : Monotone (val r i) := by
  intro x y hxy
  exact max_le_max le_rfl (min_le_min (hxy i) le_rfl)

private theorem measurable_val (r : ℝ) (i : I) : Measurable (val r i) := by
  unfold val; fun_prop

private theorem mono_total (r : ℝ) (s : Finset I) : Monotone (total r s) :=
  fun _ _ h => Finset.sum_le_sum fun i _ => mono_val r i h

private theorem measurable_total (r : ℝ) (s : Finset I) : Measurable (total r s) := by
  unfold total val; fun_prop

private theorem trim_real (r : ℝ) (x : S.Flag A) :
    x.grid.Realizes (trim r x) (fun u => max (-r) (min u r)) :=
  (x.grid.realizes_constant _).sup (x.realizes.inf (x.grid.realizes_constant _))

private theorem singleton_grid (r : ℝ) (i : I) (x : S.Flag A) :
    ∃ E : Grid (I → ℝ) (S.Cut A), E.Realizes (trim r x) (val r i) ∧
      E.Realizes (trim r x) (total r {i}) := by
  let E := x.grid.map (fun u (_ : I) => u) (by fun_prop) (fun _ _ h _ => h)
  have h : E.Realizes (trim r x) (val r i) :=
    (Grid.realizes_map_iff _ _ _ (measurable_val ..) (mono_val ..)).mpr (trim_real r x)
  exact ⟨E, h, (show total r {i} = val r i by funext; simp [total]) ▸ h⟩

variable [Fintype I]

private theorem step_grid (r : ℝ) (i : I) (x : S.Flag A) {s : Finset I} (hi : i ∉ s)
    {w : S.Flag B} {E : Grid (I → ℝ) (S.Cut B)} (hw : E.Realizes w (total r s)) :
    ∃ E' : Grid (I → ℝ) (S.Cut (A.prod B)),
      E'.Realizes (S.screen.adjoin (trim r x) w) (total r (.cons i s hi)) ∧
      E'.Realizes (S.run (.left A B) (trim r x)) (val r i) ∧
      ∀ j ∈ s, ∀ f : S.Flag B, E.Realizes f (val r j) →
        E'.Realizes (S.run (.right A B) f) (val r j) := by
  classical
  let P := S.screen.registers (Port.apart A B)
  have joint := P.joint_tensorGrid x.grid E

  let put (z : ℝ × (I → ℝ)) (j : I) := if j = i then z.1 else z.2 j
  have mput : Measurable put := by
    apply measurable_pi_iff.mpr; intro j
    by_cases h : j = i
    · simp [put, h]; fun_prop
    · simp [put, h]; fun_prop
  have oput : Monotone put := by
    intro a b h j; unfold put; split
    · exact h.1
    · exact h.2 j
  have eqi (z) : val r i (put z) = max (-r) (min z.1 r) := by simp [val,put]
  have eqj (j) (hj : j ∈ s) (z) : val r j (put z) = val r j z.2 := by
    simp [val, put, show j ≠ i by rintro rfl; exact hi hj]
  refine ⟨(P.tensorGrid x.grid E).map put mput oput, ?_, ?_, ?_⟩
  · have eqsum (z) : total r (.cons i s hi) (put z) =
        max (-r) (min z.1 r) + total r s z.2 := by
      rw [total, Finset.sum_cons, eqi, Finset.sum_congr rfl (fun j hj => eqj j hj z)]
      rfl
    apply (Grid.realizes_map_iff _ _ _ (measurable_total ..) (mono_total ..)).mpr
    simp only [eqsum]
    exact (trim_real r x).tensor P hw
  · apply (Grid.realizes_map_iff _ _ _ (measurable_val ..) (mono_val ..)).mpr
    simp only [eqi]
    exact ((trim_real r x).mapGrid P.leftHom).fst joint
  · intro j hj f hf
    apply (Grid.realizes_map_iff _ _ _ (measurable_val ..) (mono_val ..)).mpr
    simp only [eqj j hj]
    exact (hf.mapGrid P.rightHom).snd joint

variable {C : Climate S} (hc : C.Valid)
  {cell digit : I → Alphabet}
  (place : ∀ i, Port (cell i) A)
  (refPort : ∀ i, Port (digit i) (cell i))
  (apart : ∀ i j, i ≠ j → (place i).Apart (place j))
  (x : ∀ i, S.Flag (cell i)) (t r : ℝ) (mx : ∀ i, (trim r (x i)).mean = 0)

include hc apart mx

private theorem room {s : Finset I} (hs : s.Nonempty) :
    ∃ (B D : Alphabet) (p : Port B A) (q : Port D B)
      (w : S.Flag B) (E : Grid (I → ℝ) (S.Cut B)),
      (∀ j, j ∉ s → p.Apart (place j)) ∧
      (∀ a b, (q.trans p).get a = (q.trans p).get b ↔
        ∀ i ∈ s, ((refPort i).trans (place i)).get a = ((refPort i).trans (place i)).get b) ∧
      w.mean = 0 ∧
      dist w (C.tag q t) ^ 2 ≤ ∑ i ∈ s, dist (trim r (x i)) (C.tag (refPort i) t) ^ 2 ∧
      E.Realizes w (total r s) ∧
      ∀ i ∈ s, ∃ u : Port (cell i) B, u.trans p = place i ∧
        E.Realizes (S.run u (trim r (x i))) (val r i) := by
  induction hs using Finset.Nonempty.cons_induction with

  | singleton i =>
    obtain ⟨E, hi, hw⟩ := singleton_grid r i (x i)
    refine ⟨_, _, place i, refPort i, _, E, ?_, by simp, mx i, by simp, hw, ?_⟩
    · intro j hj; exact apart i j (by rintro rfl; simp at hj)
    · intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      exact ⟨.refl _, rfl, by rwa [Rack.run_refl]⟩
  | cons i s hi _ ih =>
    obtain ⟨B, D, p, q, w, E, ha, hq, mean, err, hw, hr⟩ := ih
    have a := (ha i hi).symm
    obtain ⟨E', hw', hi', hj'⟩ := step_grid r i (x i) hi hw
    refine ⟨_, _, a.pair, (refPort i).prod q, S.screen.adjoin (trim r (x i)) w, E',
      ?_, ?_, ?_, ?_, hw', ?_⟩
    · intro j hj
      simp only [Finset.mem_cons, not_or] at hj
      exact pair_apart a (apart i j (Ne.symm hj.1)) (ha j hj.2)
    · intro c d
      rw [Port.get_trans, Port.get_trans, Port.get_prod, Port.get_prod,
        Port.Apart.get_pair, Port.Apart.get_pair, Prod.mk.injEq]
      simpa using and_congr (Iff.rfl :
          (refPort i).get ((place i).get c) = (refPort i).get ((place i).get d) ↔ _)
        (hq c d)
    · rw [adjoin_mean, mx, mean, add_zero]

    · rw [adjoin_tag hc, Finset.sum_cons]
      exact (adjoin_err _ _ _ _ (mx i) (tag_mean hc ..)).trans (add_le_add le_rfl err)
    · intro j hj
      rcases Finset.mem_cons.mp hj with rfl|hj
      · exact ⟨_, a.left_pair, hi'⟩
      · obtain ⟨u, hu, he⟩ := hr j hj
        refine ⟨u.trans (.right _ _), ?_, ?_⟩
        · rw [Port.trans_assoc, a.right_pair, hu]
        · rw [Rack.run_trans]
          exact hj' j hj _ he

theorem choir [Nonempty I] :
    ∃ (D : Alphabet) (q : Port D A) (W : S.Flag A) (E : Grid (I → ℝ) (S.Cut A)),
      let v (i : I) (ω : I → ℝ) := max (-r) (min (ω i) r)
      (∀ a b, q.get a = q.get b ↔
        ∀ i, (refPort i).get ((place i).get a) = (refPort i).get ((place i).get b)) ∧
      W.mean = 0 ∧
      dist W (C.tag q t) ^ 2 ≤ ∑ i, dist (trim r (x i)) (C.tag (refPort i) t) ^ 2 ∧
      E.Realizes W (fun ω => ∑ i, v i ω) ∧
      ∀ i, E.Realizes (trim r (S.run (place i) (x i))) (v i) := by
  obtain ⟨B, D, p, q, w, E, -, hq, mean, err, hw, hr⟩ :=
    room hc place refPort apart x t r mx Finset.univ_nonempty
  refine ⟨_, q.trans p, S.run p w, (S.pushHom p).mapGrid E, by simpa using hq,
    by rwa [Rack.mean_run], by rwa [C.tag_trans, Rack.dist_run], hw.mapGrid _, ?_⟩
  intro i
  obtain ⟨u, hu, he⟩ := hr i (Finset.mem_univ _)
  have h : trim r (S.run (place i) (x i)) = S.run (place i) (trim r (x i)) := by
    simp [trim]
  rw [h, ← hu, Rack.run_trans]
  exact he.mapGrid _

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
