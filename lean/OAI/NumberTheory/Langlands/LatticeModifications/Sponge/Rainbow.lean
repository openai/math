module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment

/-! A common color for both slots, with all coordinates used on the left,
and at least the hub on the right. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply ArithmeticShtukas

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

def Rainbow (t : Terrain l (fun _ => a)) (θ : Choreo.Tune l a) : Prop :=
  ∃ H J : Qty, θ.pair.fx.White H ∧ θ.pair.fy.White J ∧
    (∀ c ∈ θ.pair.fx, 0 < H c) ∧ 0 < J θ.right ∧
    t.sched.paint θ.pair.fx (fun i => (H i : ℝ)) =
      t.sched.paint θ.pair.fy (fun i => (J i : ℝ))

private def one (f : Face) (c : Col) : ℚ := if c ∈ f then 1 else 0

private lemma one_eq {f : Face} {c} (h : c ∈ f) : one f c = 1 := ite_eq_left h
private lemma one_pos (f : Face) : ∀ c ∈ f, 0 < one f c :=
  fun _ h => (one_eq h).symm ▸ zero_lt_one

private lemma one_white (f : Face) : f.White (one f) where
  supports _ h := ite_eq_right h
  nonneg c := by
    change 0 ≤ one f c
    unfold one
    split
    · exact zero_le_one
    · rfl
  positive r h := by
    obtain ⟨⟨r, k⟩, mem, rfl⟩ := Finset.mem_image.1 h
    exact ⟨k, one_pos _ _ mem⟩


lemma Rainbow.of_equiv {t : Terrain l (fun _ => a)} {θ : Choreo.Tune l a}
    (e : θ.pair.fx ≃ θ.pair.fy)
    (hs : ∀ i, t.side i.val = t.side (e i)) (hc : ∀ i, t.colors i.val = t.colors (e i)) :
    Rainbow t θ := by
  refine ⟨_, _, one_white _, one_white _, one_pos _, one_pos _ _ θ.right.property, ?_⟩
  unfold Schedule.paint
  rw [ClockData.tint_apply, ClockData.tint_apply]
  apply Fintype.sum_equiv e
  intro i
  change (one _ i : ℝ) • S.clock.ink (t.side i) (t.colors i) =
    (one _ (e i) : ℝ) • S.clock.ink (t.side (e i)) (t.colors (e i))
  rw [one_eq i.property, one_eq (e i).property, hs, hc]

lemma Rainbow.of_map {t : Terrain l (fun _ => a)} {θ : Choreo.Tune l a}
    (p : θ.pair.Good) (m : θ.pair.fx → θ.pair.fy)
    (e : m θ.left = θ.right)
    (hs : ∀ i, t.side i.val = t.side (m i)) (hc : ∀ i, t.colors i.val = t.colors (m i)) :
    Rainbow t θ := by
  let J : Qty := fun i => ∑ c : θ.pair.fx, if i = m c then 1 else 0
  have nn (i : Col) (c : θ.pair.fx) : (0:ℚ) ≤ if i = m c then 1 else 0 := by
    split
    · exact zero_le_one
    · exact le_rfl
  have pos : 0 < J θ.right := by
    apply Finset.sum_pos' (fun _ _ => nn _ _)
    exact ⟨θ.left,Finset.mem_univ _,by rw [e, ite_eq_left rfl]; exact zero_lt_one⟩
  have w : θ.pair.fy.White J := {
    supports := by
      intro i hi
      apply Finset.sum_eq_zero
      exact fun c _ => ite_eq_right (fun h : i = m c => hi (h.symm ▸ (m c).property))
    nonneg := fun _ => Finset.sum_nonneg (fun _ _ => nn _ _)
    positive := by
      intro i hi
      rw [p.right, Finset.mem_singleton] at hi
      exact ⟨θ.right.val.2, by rw [hi, Choreo.Tune.right_coord p]; exact pos⟩ }
  refine ⟨_, J, one_white _, w, one_pos _, pos, ?_⟩
  unfold Schedule.paint
  rw [ClockData.tint_apply, ClockData.tint_apply]
  let x := fun c => S.clock.ink (t.side c) (t.colors c)
  change (∑ i : θ.pair.fx, (one θ.pair.fx i : ℝ) • x i) =
    ∑ j : θ.pair.fy, (J j : ℝ) • x j
  simp only [J, Rat.cast_sum, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (m i)]
  · rw [one_eq i.property, ite_eq_left rfl]
    dsimp only [x]
    rw [hs, hc]
  · intro j ne
    rw [ite_eq_right (ne ∘ Subtype.ext), Rat.cast_zero, zero_smul]

lemma Rainbow.of_left_single {t : Terrain l (fun _ => a)} {θ : Choreo.Tune l a}
    (p : θ.pair.Good)
    (singleton : θ.pair.fx = {θ.left.val})
    (hs : t.side θ.left = t.side θ.right) (hc : t.colors θ.left = t.colors θ.right) :
    Rainbow t θ := by
  have eq (i : θ.pair.fx) : i.val = θ.left :=
    Finset.mem_singleton.mp (singleton ▸ i.property)
  exact .of_map p (fun _ => θ.right) rfl
    (fun i => (eq i).symm ▸ hs) (fun i => (eq i).symm ▸ hc)

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
