module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Scene
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Event
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Start
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit

/-!
# Player measurements in zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

abbrev Meter := (i : ℕ) → Biscore (a.d i).F.Single

/-- Positive-side lower bound at threshold p. -/
def bin (P : a.Meter) (p : ℕ → ℝ) :=
  a.see fun i => (P i).pos.ge (p i)

/-- Binary test with complement. -/
def ask (P : a.Meter) (p : ℕ → ℝ) : Event a.scene.F where
  yes := a.bin P p
  no := a.see fun i => (P i).neg.gt (-p i)
  both := by
    constructor
    · rw [disjoint_iff]
      change a.see _ = a.see _
      exact congrArg a.see (funext fun i => ((P i).isCompl _).inf_eq_bot)
    · rw [codisjoint_iff]
      change a.see _ = a.see _
      exact congrArg a.see (funext fun i => ((P i).isCompl _).sup_eq_top)

variable {P : a.Meter} {p q : ℕ → ℝ}

lemma ask_splits {x : a.seqF} (h : ∀ i, (P i).Splits (x i)) :
    (a.ask P p).Splits (a.see x) := congrArg a.see (funext fun i => h i _)

lemma ask_comm {Q' : a.Meter} (h : ∀ i, (P i).Comm (Q' i)) :
    (a.ask P p).Comm (a.ask Q' q) :=
  ⟨a.ask_splits (fun i => (h i).1 _), a.ask_splits (fun i => (h i).2.gt _)⟩

lemma ask_flat (h : ∀ i, FlatKey (a.d i).toDesk (P i)) :
    a.scene.Horiz (a.ask P p).yes ∧ a.scene.Horiz (a.ask P p).no := by
  refine ⟨a.see_flat (fun i => h i (.inl ⟨_,rfl⟩)), a.see_flat (fun i => ?_)⟩
  obtain ⟨_,r⟩ := (h i).lift
  rw [← r,Biscore.push_neg,RankHom.gt_mapScore]
  exact ⟨_,rfl⟩

def temp (z : ℝ) (i) := z*a.c.q i

variable {v L s : ℝ}

lemma cold_bin (h : ∀ i, Bell (P i).pos (a.temp v i))
    (hs : 0 < s) (pay : a.T < 2*s*L - s^2*v) :
    a.bin P (a.temp L) = ⊥ := by
  apply (Zoom.see_eq_bot _).mpr
  refine (a.zoom_price pay).mono (Filter.Eventually.of_forall fun i => ⟨rk_nonneg _, ?_⟩)
  have g := ((h i).scale hs.le).upper (a.d i).F.len_one (a.temp L i * s)
  rw [Score.ge_scale _ hs,mul_div_cancel_right₀ _ hs.ne'] at g
  exact g.trans_eq (by unfold price temp; congr 1; ring)

lemma warm_bin (h : ∀ i, Bell (P i).pos (a.temp v i))
    (hs : 0 < s) (pay : a.T < 2*s*L - s^2*v) :
    a.bin P (a.temp (-L)) = ⊤ := by
  let e := a.ask P (a.temp (-L))
  have n : e.no ≤ a.bin (-P) (a.temp L) := by
    refine a.zoom.monotone fun i => ?_
    change (P i).neg.gt (-a.temp (-L) i) ≤ (P i).neg.ge _
    rw [temp,neg_mul,neg_neg]
    exact (P i).neg.gt_le_ge _
  rw [a.cold_bin (fun i => (h i).neg) hs pay] at n
  simpa only [le_bot_iff.mp n,sup_bot_eq] using! e.both.sup_eq_top

lemma floor_unit (h : ∀ i, Bell (P i).pos (a.c.q i)) :
    a.bin P (a.temp (-a.H)) = ⊤ :=
  a.warm_bin (v:=1) (fun i => by simpa [temp] using h i) a.hp
    (by linarith [a.ceilT])

/-- Can cut any nonzero X first high here, then project low one step later,
without vanishing. -/
lemma bin_step (h : ∀ i, Bell (P i).pos (a.temp v i))
    {x : a.scene.F} (ne : x ≠ ⊥) {d : ℝ} (hd : 0 < d) :
    ∃ s : ℝ, x ⊓ a.bin P (a.temp s) ≠ ⊥ ∧ x ⊓ a.bin P (a.temp (s+d)) = ⊥ := by
  by_contra! k
  let L := (a.T+v+1)/2
  have lo := a.warm_bin (L:=L) h zero_lt_one (by unfold L; linarith)
  have f (n : ℕ) : x ⊓ a.bin P (a.temp (-L + n*d)) ≠ ⊥ := by
    induction n with
    | zero => simpa [lo]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul, ← add_assoc]
      exact k _ ih
  obtain ⟨n,p⟩ := exists_nat_gt (2*L/d)
  rw [div_lt_iff₀ hd] at p
  apply f n
  rw [a.cold_bin h zero_lt_one,inf_bot_eq]
  unfold L at *
  linarith

lemma cut_window (h : ∀ i, Bell (P i).pos (a.temp v i))
    {x : a.scene.F} (ne : x ≠ ⊥) {d : ℝ} (hd : 0 < d) :
    ∃ s : ℝ, (a.ask (-P) (a.temp (-(s+d)))).proj (x ⊓ a.bin P (a.temp s)) ≠ ⊥ := by
  obtain ⟨s,g,b⟩ := a.bin_step h ne hd
  refine ⟨s,fun eq => ?_⟩
  have no : (a.ask (-P) (a.temp (-(s+d)))).no ≤ a.bin P (a.temp (s+d)) := by
    refine a.zoom.monotone fun i => ?_
    change (P i).pos.gt (-a.temp (-(s+d)) i) ≤ _
    rw [temp,neg_mul,neg_neg]
    exact (P i).pos.gt_le_ge _
  rw [← le_bot_iff, Event.proj_le, bot_inf_eq,bot_sup_eq] at eq
  exact g (le_bot_iff.mp ((le_inf inf_le_left (eq.trans no)).trans_eq b))

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
