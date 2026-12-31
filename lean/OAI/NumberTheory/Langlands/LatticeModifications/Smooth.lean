module

public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs

/-!
# Local smoothing

Raw repair by recursion. On an epoch of fixed badge set, tests stable
under repair by Works; need pass at nonempty words in the unrepaired
choice. We provide the optimizer used away from prescribed subdecks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Script.Plan

variable {S : Script} {x y : S.Plan} {s t w : Sigils}

/-- Agreement at every subword. -/
def Match (x y : S.Plan) (s : Sigils) : Prop := ∀ w, w ⊆ s → x w = y w

lemma Match.refl (x : S.Plan) (s) : Match x x s := fun _ _ ↦ rfl

lemma Match.symm (h : Match x y s) : Match y x s := fun w hw ↦ (h w hw).symm

lemma Match.trans {z} (h : Match x y s) (h' : Match y z s) : Match x z s :=
  fun w hw ↦ (h w hw).trans (h' w hw)

lemma Match.mono (h : Match x y t) (e : s ⊆ t) : Match x y s := fun _ hw ↦ h _ (hw.trans e)

lemma On.mono (h : x.On t) (e : s ⊆ t) : x.On s := fun _ hw ↦ h _ (hw.trans e)

lemma Match.on (h : Match x y s) (hx : x.On s) : y.On s := by
  intro w hw
  rw [Aligned, ← h w hw, ← S.localize _ (x := x)]
  · exact hx _ hw
  · exact fun _ ha ↦ h _ (ha.1.trans hw)

lemma match_empty (hx : x.On s) (hy : y.On t) : Match x y ∅ := by
  intro w hw
  obtain rfl : w = ∅ := Finset.subset_empty.mp hw
  rw [← hx ∅ (Finset.empty_subset _), ← hy ∅ (Finset.empty_subset _)]
  exact S.empty_unique ..

open Classical in
/-- Tying from the bottom up. -/
def repair (x : S.Plan) : S.Plan :=
  wellFounded_lt.fix (C := S.entry)
    (fun w g => S.tie w (x w) (fun a ↦ if h : a < w then g a h else default))

lemma repair_eq (x : S.Plan) (w) : x.repair w = S.tie w (x w) x.repair := by
  rw [repair, WellFounded.fix_eq]
  exact S.localize _ fun a h => dite_eq_left h

lemma on_repair (x : S.Plan) (s) : x.repair.On s := by
  intro w _
  rw [Aligned, repair_eq x w, S.twice]

/-- Preservation of a prescribed compatible plan. -/
lemma Match.repair (h : Match x y s) (hy : y.On s) : Match x.repair y s := by
  intro w hw
  induction w using WellFounded.induction (wellFounded_lt (α := Sigils)) with
  | h w ih =>
    rw [repair_eq, h w hw, S.localize (y := y) _ (fun a ha => ih a ha (ha.1.trans hw))]
    exact hy w hw

end Script.Plan


open Filter

namespace Agenda

section best

variable {S : Script} (A : Agenda S)

open Classical in
/-- A choice maximizing the passed initial segment, up to a cap. -/
def best (w : Sigils) (N : ℕ) : S.entry w :=
  Classical.epsilon fun p =>
    ∀ n ≤ N, (∃ q, ∀ k < n, A w q k) → ∀ k < n, A w p k

lemma best_spec {w : Sigils} {n N : ℕ} (hn : n ≤ N)
    (h : ∃ q, ∀ k < n, A w q k) : ∀ k < n, A w (best A w N) k := by
  classical
  unfold best
  let P t := ∃ q, ∀ k < t, A w q k
  have hm : P (Nat.findGreatest P N) := Nat.findGreatest_spec hn h
  obtain ⟨q, hq⟩ := hm
  let E p := ∀ n ≤ N, P n → ∀ k < n, A w p k
  have hex : ∃ p, E p :=
    ⟨q, fun _ hn h _ hk ↦ hq _ (hk.trans_le (Nat.le_findGreatest hn h))⟩
  exact Classical.epsilon_spec hex n hn h

/-- Optimize up to the largest zoom, independently of anything else. -/
def autoPlan : S.Plan := fun w => best A w (w.sup Prod.snd)

end best

variable {I : Type} {S : I → Script} {A : ∀ i, Agenda (S i)} {V : UFrame I}
variable {x y : ∀ i, (S i).Plan} {s t : I → Sigils}

lemma Pass.congr {p q} (hp : Pass A V s p) (h : ∀ᶠ i in V.f, p i = q i) : Pass A V s q :=
  fun n ↦ (h.and (hp n)).mono fun _ h => h.1 ▸ h.2

lemma Pass.best {p} (hp : Pass A V s p)
    (h : Tendsto (fun i => (s i).sup Prod.snd) V.f atTop) :
    Pass A V s (fun i => autoPlan (A i) (s i)) := by
  intro n
  have : ∀ᶠ i in V.f, ∀ k ∈ Set.Iio (n+1), A i (s i) (p i) k :=
    (eventually_all_finite (Set.finite_Iio _)).mpr fun k _ => hp k
  filter_upwards [this, h.eventually (eventually_ge_atTop (n+1))] with i hi hn
  exact best_spec _ hn ⟨_, hi⟩ n (Nat.lt_succ_self n)

lemma Checks.mono (h : Checks A V t x) (e : ∀ᶠ i in V.f, s i ⊆ t i) :
    Checks A V s x :=
  fun n ↦ (e.and (h n)).mono fun _ h _ hw => h.2 _ (hw.trans h.1)

lemma Checks.congr (h : Checks A V s x) (e : ∀ᶠ i in V.f, (x i).Match (y i) (s i)) :
    Checks A V s y :=
  fun n ↦ (e.and (h n)).mono fun _ h w hw => h.1 w hw ▸ h.2 w hw

lemma Checks.pass (h : Checks A V t x) (e : ∀ᶠ i in V.f, s i ⊆ t i) :
    Pass A V s (fun i => x i _) :=
  fun n ↦ (e.and (h n)).mono fun _ h => h.2 _ h.1

/-- Raw checks ignoring empty word. -/
def Loose (A : ∀ i, Agenda (S i)) (V : UFrame I) (s : I → Sigils)
    (x : ∀ i, (S i).Plan) : Prop :=
  ∀ n, ∀ᶠ i in V.f, ∀ w, w ⊆ s i → w.Nonempty → A i w (x i w) n

variable {P : Badges} {z : I → Badge → ℕ}

private lemma finite_subsets (P : Badges) : (Set.Iic P).Finite :=
  P.powerset.finite_toSet.subset fun _ h => Finset.mem_powerset.mpr h

lemma checks_of_pass (e : ∀ᶠ i in V.f, s i = P.withZoom (z i))
    (h : ∀ b : Badges, b ⊆ P →
      Pass A V (fun i => b.withZoom (z i)) (fun i => x i _)) : Checks A V s x := by
  intro n
  have : ∀ᶠ i in V.f, ∀ b : Badges, b ∈ Set.Iic P →
      A i (b.withZoom (z i)) (x i _) n :=
    (eventually_all_finite (finite_subsets _)).mpr fun b hb => h b hb n
  filter_upwards [this, e] with i hi e w hw
  rw [e] at hw
  rw [← Sigils.withZoom_forget hw]
  exact hi _ ((Sigils.forget_mono hw).trans (by simp))

lemma Works.auto (h : Works A V P z) (e : ∀ᶠ i in V.f, s i = P.withZoom (z i))
    (hz : ∀ b ∈ P, Tendsto (fun i => z i b) V.f atTop) :
    Loose A V s (fun i => autoPlan (A i)) := by
  intro n
  let T i (w : Sigils) := w.Nonempty → A i w (autoPlan (A i) w) n
  have : ∀ᶠ i in V.f, ∀ b ∈ Set.Iic P, T i (b.withZoom (z i)) := by
    refine (eventually_all_finite (finite_subsets _)).mpr fun b hb => ?_
    obtain hempty|⟨a, ha⟩ := Finset.eq_empty_or_nonempty b
    · simp [T, hempty]
    obtain ⟨p, hp⟩ := h.pass b hb
    have hl : Tendsto (fun i => (b.withZoom (z i)).sup Prod.snd) V.f atTop :=
      tendsto_atTop_mono (fun i ↦ Finset.le_sup (f := Prod.snd)
        (Badges.mem_withZoom.mpr ⟨ha, rfl⟩)) (hz a (hb ha))
    exact (hp.best hl n).mono fun _ hi _ => hi
  filter_upwards [this, e] with i hi e w hw
  rw [e] at hw
  rw [← Sigils.withZoom_forget hw]
  exact hi _ ((Sigils.forget_mono hw).trans (by simp))

lemma Works.repair (h : Works A V P z) (e : ∀ᶠ i in V.f, s i = P.withZoom (z i))
    (hx : Loose A V s x) :
    Checks A V s (fun i => (x i).repair) := by
  apply checks_of_pass e
  intro b hb
  induction b using WellFounded.induction (wellFounded_lt (α := Badges)) with
  | h b ih =>
    have k := h.after b hb (fun i => (x i).repair) (fun _ hl => ih _ hl (hl.1.trans hb))
    simp_rw [Script.Plan.repair_eq _ (b.withZoom _)]
    obtain he | hn := Finset.eq_empty_or_nonempty b
    · obtain ⟨p, hp⟩ := h.pass b hb
      refine (k p hp).congr (.of_forall fun i => ?_)
      have aux (w : Sigils) (he : w = ∅) (a b : (S i).entry w) y z :
          (S i).tie w a y = (S i).tie w b z := by
        subst w; exact (S i).empty_unique ..
      exact aux _ (by simp [he]) ..
    apply k
    intro n
    filter_upwards [hx n, e] with i hi e
    rw [e] at hi
    exact hi _ (Badges.withZoom_mono hb) (hn.image _)

end Agenda
end OAI.NumberTheory.Langlands.LatticeModifications
