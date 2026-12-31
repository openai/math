module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Echo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Visit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.ForwardAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.VisitFacts
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Ask

/-!
# Hearing the centre pitch

Two consequences of hearing cheap prices from all remotes of the auxiliary forum.
* The weak-probe trace cap, on *increments* — via physical transfer.
* A coarser bound also on the absolute price in low orientation — via
  priced row combinations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station

variable {e : Station P}

def State.hear (y : e.State) (F : Forum e.g) (b : Ori) (n j : ℕ) (t : ℝ) :=
  ask e.c y.p b (F.stage y.y) (e.scalar j (dial b t)) (e.raw F b n)

variable [PriceAPI]

lemma Echo.combine (h : e.Healthy) {F : Forum e.g} {t c} (he : e.Echo F .low t c)
    (X : Screen e.g.S) {A} (p : Port e.hidden A) (y : X.Flag A) (w : F.Pane) :
    price e.c p .low X y (e.scalar 2 0) (e.raw F .low 0 w) ≤
      ∑ i, (price e.c p .low X y (e.scalar 1 0) (e.raw F .low (t i) w)
        + X.rank * e.M ^ 55) := by
  have := h.nt
  have g := PriceAPI.get h.valid p X
  rw [he.eqn w]
  generalize (Finset.univ : Finset P.J) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, g.zero]
  | @insert i s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn, add_comm, ← sub_neg_eq_add,
      ← neg_smul]
    apply (g.combine y (e.scalar 1 0) ..).trans
    rw [add_assoc, add_comm]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (he.fee rfl w i) X.rank_nonneg)) ih

lemma Echo.bound (h : e.Healthy) (y : e.State) {F : Forum e.g} {t c}
    (he : e.Echo F .low t c) (g : F.scene.Sound) (hr : F.scene.rank = 1) :
    y.hear F .low 0 2 0 ≤ ∑ i, (y.hear F .low (t i) 1 0 + e.M ^ 55) := by
  rw [State.hear, ask_eq _ _ _ _ g]
  apply (Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left
    (he.combine h _ _ _ w) (g.nonneg w))).trans
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simp only [mul_add, Finset.sum_add_distrib]
  rw [State.hear, ask_eq _ _ _ _ g]
  refine add_le_add le_rfl ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [← g.rank_eq, hr, one_mul]

end Station

namespace Farm

variable {f : Farm P U} {y : f.State} {B : I → Box} {b : Ori}

abbrev Hall (f : Farm P U) := ∀ i, Forum (f i).g

def hears (y : f.State) (F : f.Hall) (b : Ori) (n : I → ℕ) (j : ℕ) (t : ℝ) (i : I) :=
  (y i).hear (F i) b (n i) j t

structure Hearing (y : f.State) (B : I → Box) (b : Ori) (F : f.Hall) : Prop extends f.Healthy where
  mid : f.s.Mid B
  valid : ∀ᶠ i in U.f, (F i).Valid (f.s i) (side b) (B i)
  good : ∀ᶠ i in U.f, (F i).p ∈ P.sig.good
  remote {n j t} : f.s.Plays n → (j = E.level b ∨ b = .low ∧ j = 1) → 0 ≤ t →
    AtMost U (hears y F b n j t) (Real.exp (-2*t) / 2)

namespace Hall

variable (F : f.Hall) (y : f.State)

abbrev visit : Visit y where
  pane i := (F i).Pane
  stage i := (F i).stage (y i).y

abbrev row (b : Ori) (n : I → ℕ) : (F.visit y).cal.Row :=
  (F.visit y).row b (fun i => (F i).addr (n i))

lemma quote (b n j i t) :
    (F.visit y).cal.quote j b (F.row y b n) i t = hears y F b n j t i := by
  cases b <;> rfl

end Hall

namespace Hearing

variable {F : f.Hall} (h : Hearing y B b F)

include h in
lemma echoes : ∃ (t : I → P.J → ℕ) (c : ∀ i, (F i).Pane → P.J → P.E),
    (∀ᶠ i in U.f, (f i).Echo (F i) b (t i) (c i)) ∧
    (∀ k, f.s.Plays (fun i => t i k)) := by
  have : ∀ᶠ i in U.f, ∃ t c, (f i).Echo (F i) b t c := by
    filter_upwards [h.ok, h.mid, h.valid, h.good] with i hi m v g using hi.echo m v g
  obtain ⟨t,ht⟩ := U.eventually_exists.mp this
  obtain ⟨c,hc⟩ := U.eventually_exists.mp ht
  exact ⟨t,c,hc,fun k => hc.mono fun _ u => u.pitch k⟩

variable [PriceAPI]

lemma absolute (h : Hearing y B .low F) :
    ∀ᶠ i in U.f, hears y F .low 0 2 0 i + 1 ≤ (f i).M ^ 57 := by
  obtain ⟨t,c,echo,play⟩ := h.echoes
  have hs : ∀ᶠ i in U.f, ∀ k, (y i).hear (F i) .low (t i k) 1 0 ≤ 1 :=
    eventually_all.mpr fun k => h.remote (play k) (.inr ⟨rfl,rfl⟩) le_rfl _ (by norm_num)
  filter_upwards [h.ok, h.valid, echo, hs,
    f.lim_M.eventually (eventually_ge_atTop (Fintype.card P.J : ℝ))]
    with i hi v he hs card
  have u := hi.large
  have g : hears y F .low 0 2 0 i ≤ (f i).M * (1 + (f i).M ^ 55) := by
    apply (he.bound hi (y i) v.sound v.rank).trans
    apply (Finset.sum_le_sum (fun k _ => add_le_add (hs k) le_rfl)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card (by linarith only [u.big 55])
  linarith only [g, u.grows 1 57, u.grows 56 57, u.big 57]

include h

lemma cap_play {n} (hn : f.s.Plays n) :
    (F.visit y).cal.Cap (E.level b) b (F.row y b n) := by
  intro t u ht _ ε he
  have g := h.remote hn (.inl rfl) ht.le _ (lt_add_of_pos_right _ he)
  filter_upwards [g, h.ok, h.valid] with i g hi v
  have := hi.nt
  rw [F.quote, F.quote]
  exact (sub_le_self _ (ask_nonneg _ _ hi.valid _ v.sound ..)).trans g

variable [Realizable]

lemma cap : (F.visit y).cal.Cap (E.level b) b (F.row y b 0) := by
  have g : (F.visit y).cal.Valid :=
    h.toFit.valid (h.valid.mono fun _ v => ⟨v.sound, v.rank⟩)
  obtain ⟨t,c,echo,play⟩ := h.echoes
  let γ := fun (z : (F.visit y).cal.Pane) k => P.σ (c z.1 z.2 k)
  refine (Realizable.package ..).transfer g (γ := γ) 0 ?_ ?_ (fun k => h.cap_play (play k))
  · rw [Calendar.Expansion, (F.visit y).eventually_all]
    exact echo.mono fun i e w => ⟨c i w, fun k => ⟨e.modest w k, rfl⟩, e.eqn w⟩
  · intro k
    have l : Tendsto (fun i => 4 * |P.η (f i).m|) U.f (𝓝 0) := by
      simpa using f.lim_eta.abs.const_mul 4
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (l.comp (F.visit y).tends))
    exact (F.visit y).eventually_all.mpr (echo.mono fun _ e w => e.close w k)

theorem probe {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) :
    AtMost U (fun i => hears y F b 0 (E.level b) t i - hears y F b 0 (E.level b) u i)
      (Real.exp (-2*t) / 2) := by
  intro r hr
  simpa only [F.quote, add_sub_cancel] using h.cap t u ht hu _ (sub_pos.mpr hr)

end Hearing
end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
