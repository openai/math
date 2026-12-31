module

public import OAI.NumberTheory.Langlands.LatticeModifications.Linked
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs

/-!
# Speed perturbations

For passage from rational to real velocities. Box domains ordered
contravariantly; strict speed regimes open.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Topology

lemma rat_descenders {I : Type*} (x : I → ℝ) :
    ∃ y : ℕ → I → ℝ, Tendsto y atTop (𝓝 x) ∧
      (∀ n i, x i < y n i) ∧ (∀ n i, ∃ q : ℚ, (q:ℝ) = y n i) := by
  choose y _ lt lim using fun i => Real.exists_seq_rat_strictAnti_tendsto (x i)
  exact ⟨fun n i => y i n,tendsto_pi_nhds.mpr lim,fun n i => lt i n,fun n i => ⟨_,rfl⟩⟩

lemma rat_ascenders {I : Type*} (x : I → ℝ) :
    ∃ y : ℕ → I → ℝ, Tendsto y atTop (𝓝 x) ∧
      (∀ n i, y n i < x i) ∧ (∀ n i, ∃ q : ℚ, (q:ℝ) = y n i) := by
  choose y _ lt lim using fun i => Real.exists_seq_rat_strictMono_tendsto (x i)
  exact ⟨fun n i => y i n,tendsto_pi_nhds.mpr lim,fun n i => lt i n,fun n i => ⟨_,rfl⟩⟩

namespace ClockData
variable {L : Type} [Fintype L] {c : ClockData L}
  {w : c.Panel → ℝ} {p : ℕ} {l : List L} {t : c.Color}

private lemma pair_room {f : L → (c.Panel → ℝ) → ℝ} (cf : ∀ i, Continuous (f i))
    (pair : l.Pairwise fun i j => f j w < w (.inl i))
    (ratio : ∀ i j, f j w < p * w (.inl i)) :
    ∀ᶠ v in 𝓝 w, (l.Pairwise fun i j => f j v < v (.inl i)) ∧ ∀ i j, f j v < p * v (.inl i) := by
  have cmp : ∀ᶠ v in 𝓝 w, ∀ i j, f j w < w (.inl i) → f j v < v (.inl i) := by
    simp only [eventually_all]
    exact fun i j h => (isOpen_lt (cf _) (continuous_apply _)).mem_nhds h
  apply eventually_and.mpr
  refine ⟨cmp.mono (fun _ h => pair.imp (h _ _)),?_⟩
  simp only [eventually_all]
  exact fun i j => (isOpen_lt (cf _) (continuous_const.mul (continuous_apply _))).mem_nhds (ratio i j)

lemma Native.has_room (h : c.Native p l w) : ∀ᶠ w' in 𝓝 w, c.Native p l w' := by
  have pos : ∀ᶠ v in 𝓝 w, ∀ i, 0 < v i :=
    eventually_all.mpr fun i => (isOpen_lt continuous_const (continuous_apply _)).mem_nhds (h.pos i)
  filter_upwards [pos,pair_room (f:=fun i v => v (.inl i)) (fun _ => continuous_apply _)
    h.pairwise h.ratio] with _ pos a
  exact ⟨pos,a.1,a.2⟩

lemma Spans.has_room (h : c.Spans p l t w) : ∀ᶠ w' in 𝓝 w, c.Spans p l t w' := by
  filter_upwards [h.native.has_room,pair_room (f:=fun i v => c.reach t v (.inl i))
    (fun _ => (continuous_apply _).mul continuous_const) h.pairwise h.ratio] with _ n a
  exact ⟨n,a.1,a.2⟩

lemma contact_speed_cont (pos : ∀ i, 0 < w i) (H) (j) :
    ContinuousAt (fun w' => c.contact w' H j) w := by
  unfold contact contactRed ctCoeff ctPanel
  unfold ContinuousAt
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro a _
  apply tendsto_const_nhds.mul
  apply tendsto_const_nhds.mul
  apply tendsto_finsetProd
  intro i _
  exact ((((continuous_apply i).continuousAt.tendsto.inv₀ (pos i).ne').pow _).mul
    tendsto_const_nhds).mul tendsto_const_nhds

end ClockData

lemma Arrangement.dilate_boxSpeed {n} {E Leg : Type} (A : Arrangement n E Leg)
    {p : ℝ} {w' w : A.clock.Panel → ℝ} {t t' : ℝ}
    (hp : 0 ≤ p) (lt : t' ≤ t) (le : ∀ i, w' i * t' ≤ w i * t) :
    ∀ i, A.boxSpeed p w' i * t' ≤ A.boxSpeed p w i * t := by
  unfold boxSpeed
  rintro (i|i)
  · cases i using Fin.cases with
    | zero =>
      rw [Profile.boxWeight_zero, Profile.boxWeight_zero]
      generalize Fin.last _ = i
      cases i using Fin.cases with
      | zero => exact mul_le_mul_of_nonneg_left lt zero_le_one
      | succ i =>
        rw [Fin.cases_succ, Fin.cases_succ, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (le _) hp
    | succ i =>
      rw [Profile.boxWeight_succ, Profile.boxWeight_succ]
      exact le _
  · exact le _

lemma Arrangement.lower_boxSpeed {n} {E Leg : Type} (A : Arrangement n E Leg)
    {p : ℝ} {w' w : A.clock.Panel → ℝ} (hp : 0 ≤ p) (le : w' ≤ w) :
    A.boxSpeed p w' ≤ A.boxSpeed p w := by
  intro i
  simpa using A.dilate_boxSpeed (w':=w') (w:=w) hp (le_refl 1)
    (fun k => by simpa using le k) i

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w w' : S.clock.Panel → ℝ} {t t' : ℝ}

namespace FieldSetup.Scope.Quake

lemma Contact.dilate {q : l.Quake} {x y}
    (h : q.Contact w t x y) (lt : t' ≤ t) (le : ∀ i, w' i * t' ≤ w i * t) :
    q.Contact w' t' x y := by
  exact Tags.String.Box.mono h (fun _ _ e => Witt.Frame.ideal_anti <|
    div_le_div_of_nonneg_right e
      (Real.log_pos (Nat.one_lt_cast.mpr p.2.one_lt)).le)
    ((q.arr false).dilate_boxSpeed (Nat.cast_nonneg _) lt le)

lemma Contact.slower {q : l.Quake} {x y}
    (h : q.Contact w t x y) (ht : 0 ≤ t) (le : w' ≤ w) :
    q.Contact w' t x y :=
  h.dilate le_rfl (fun i => mul_le_mul_of_nonneg_right (le i) ht)

lemma Pair.Link.dilate {q q' : l.Quake} {x : q.Pair} {y : q'.Pair} {g}
    (h : x.Link y w t g) (lt : t' ≤ t) (le : ∀ i, w' i * t' ≤ w i * t) :
    x.Link y w' t' g :=
  let ⟨a,e,c⟩ := h
  ⟨a,e,c.dilate lt le⟩

lemma Pair.Link.slower {q q' : l.Quake} {x : q.Pair} {y : q'.Pair} {g}
    (h : x.Link y w t g) (ht : 0 ≤ t) (le : w' ≤ w) :
    x.Link y w' t g :=
  h.dilate le_rfl (fun i => mul_le_mul_of_nonneg_right (le i) ht)

end FieldSetup.Scope.Quake

lemma Venue.Pose.Linked.dilate {y : ℕ → S.QuakeShape} {v : Venue l y} {Z}
    {P : v.Pose Z} {r s Ω}
    (h : P.Linked r s w t Ω) (lt : t' ≤ t) (le : ∀ i, w' i * t' ≤ w i * t) :
    P.Linked r s w' t' Ω :=
  let ⟨hr,hs,g,hg,a⟩ := h
  ⟨hr,hs,g,hg,a.dilate lt le⟩

lemma Venue.Pose.Linked.slower {y : ℕ → S.QuakeShape} {v : Venue l y} {Z}
    {P : v.Pose Z} {r s Ω}
    (h : P.Linked r s w t Ω) (ht : 0 ≤ t) (le : w' ≤ w) :
    P.Linked r s w' t Ω :=
  h.dilate le_rfl (fun i => mul_le_mul_of_nonneg_right (le i) ht)

end OAI.NumberTheory.Langlands.LatticeModifications
