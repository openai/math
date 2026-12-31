module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Station.Book
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.Cost

/-! Maximal account argument. Future gain available rules out price violations.
Uses internal maximization over station states and step counts; external
negligible-pressure conditions do not enter the invariant. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

lemma Station.book_max {e : Station P} {B n y} (h : e.Book B n y) :
    ∃ m z, e.Book B m z ∧ ∀ z', ¬ e.Book B (m+1) z' := by
  classical
  let p i := ∃ y, e.Book B i y
  let m := Nat.findGreatest p e.cap
  have g : p m := Nat.findGreatest_spec h.ledger.le_cap (show p n from ⟨y, h⟩)
  obtain ⟨z, hz⟩ := g
  refine ⟨m, z, hz, ?_⟩
  intro z' hz'
  have u : m+1 ≤ m := Nat.le_findGreatest hz'.ledger.le_cap (show p (m+1) from ⟨z', hz'⟩)
  omega

namespace Farm

open Analysis.Langlands

variable (f : Farm P U)

/-- Account on a farm. -/
def Account (B : I → ℝ) (n : I → ℕ) (y : f.State) :=
  ∀ᶠ i in U.f, (f i).Book (B i) (n i) (y i)

/-- Price improvement property. -/
structure Driven (B : I → ℝ) : Prop where
  moderate : Moderate f.s.M (U.cls B)
  seed : ∃ y, f.Account B (fun _ => 0) y
  step {n y} (h : f.Account B n y) {H} (hb : f.s.High H) {a} (ha : 0 ≤ a)
      (high : ∀ᶠ i in U.f, goal a + 3/(f i).H ≤ (y i).hi (H i) a) :
    ∃ z, f.Account B (fun i => n i + 1) z

lemma H_pow_eq (n : ℕ) :
    U.cls (fun i => (f i).H ^ n) = f.s.M ^ (120*n) := by
  unfold Frame.M
  ultra with i
  exact (pow_mul ..).symm

lemma moderate_H (n : ℕ) :
    Moderate f.s.M (U.cls (fun i => (f i).H ^ n)) := by
  rw [f.H_pow_eq]
  exact moderate_self.pow _

lemma tiny_le {x} (h : Negligible f.s.M (U.cls x)) (n : ℕ) :
    ∀ᶠ i in U.f, x i ≤ 1 / (f i).H ^ n := by
  have g := (le_abs_self _).trans (f.s.m_huge.negligible_iff.mp h (120*n))
  rw [← f.H_pow_eq, ← one_div] at g
  ultra at g
  exact g

lemma cost_le {x y} (h : f.s.CostLE (U.cls x) (U.cls y)) (n : ℕ) :
    ∀ᶠ i in U.f, x i ≤ y i + 1 / (f i).H ^ n := by
  obtain ⟨d, hd, he⟩ := h.bound
  obtain ⟨z, rfl⟩ := U.cls_surjective d
  ultra [he, f.tiny_le hd n] with i g l
  exact g.trans (add_le_add le_rfl l)

variable {f} {B : I → ℝ} {n : I → ℕ} {y : f.State}

lemma Account.max (h : f.Account B n y) :
    ∃ m z, f.Account B m z ∧ ∀ z', ¬ f.Account B (fun i => m i + 1) z' := by
  obtain ⟨m, g⟩ := U.eventually_exists.mp (h.mono fun _ u => Station.book_max u)
  obtain ⟨z, g⟩ := U.eventually_exists.mp g
  refine ⟨m, z, g.mono (fun _ h => h.1), ?_⟩
  intro z' hz'
  obtain ⟨i, g, h⟩ := (g.and hz').exists
  exact g.2 _ h

lemma Account.radius (h : f.Account B n y) (hb : Moderate f.s.M (U.cls B)) :
    Moderate f.s.M (U.cls fun i => (n i + 1 : ℝ) * B i) := by
  have hn : Moderate f.s.M (U.cls fun i => (n i : ℝ)) := by
    apply (f.moderate_H 20).of_le
    · ultra with i; positivity
    unfold Account at h
    ultra [h] with i hi
    rw [← Station.cap_eq]
    exact_mod_cast hi.ledger.le_cap
  have j : U.cls (fun i => (n i + 1 : ℝ)*B i) =
      (U.cls (fun i => (n i : ℝ)) + 1) * U.cls B := by ultra with i; rfl
  exact j.symm ▸ (hn.add moderate_one).mul hb

lemma Account.active (h : f.Account B n y) :
    f.s.Activated f.geo (fun i => (n i + 1 : ℝ)*B i) (fun i => (y i).y) :=
  h.mono fun _ h => h.active

lemma Account.low (h : f.Account B n y) (u : f.Healthy)
    {L : I → Box} (hL : f.s.Low L) {j : ℕ} (hj : j = 1 ∨ j = 2)
    {t : ℝ} (ht : 0 ≤ t) :
    AtMost U (fun i => (y i).term .low .low ((f i).scalar j t) (L i)) (goal t) := by
  intro r hr
  have lim : Tendsto (fun i => (f i).reserve t + 2*(Noise.loss (f i).k*|t|)) U.f (𝓝 (goal t)) := by
    simpa using (f.lim_reserve t).add ((f.lim_loss.mul_const |t|).const_mul 2)
  filter_upwards [h, u.ok, hL, f.lim_M.eventually (eventually_ge_atTop |t|),
    lim.eventually (ge_mem_nhds hr)] with i hi g l ti ri
  have mt (k : ℕ) (hk : 1 ≤ k) : |t| ≤ (f i).M ^ k :=
    ti.trans (by simpa using g.large.pow_mono hk)
  refine (g.dial_low _ _ (by omega) (mt 87 (by decide))).trans
    ((add_le_add (hi.low l j hj t ht ?_) le_rfl).trans ri)
  have tH := ((le_abs_self t).trans ti).trans g.M_le
  linarith only [tH, g.gain 1 21, g.gain 20 21, g.n_le hi.ledger.le_cap, g.unit 21]

theorem Driven.exists_pulsed (d : f.Driven B) (u : f.Healthy) :
    ∃ y, f.Pulsed y := by
  obtain ⟨y₀, h₀⟩ := d.seed
  obtain ⟨n, y, h, maximal⟩ := h₀.max
  refine ⟨y, ⟨_, h.radius d.moderate, h.active⟩,
    fun {_} hb {_} hj {_} ht => h.low u hb hj ht, ?_⟩
  intro H hb a ha r hr
  change goal a < r at hr
  change ∀ᶠ i in U.f, (y i).hi (H i) a ≤ r
  by_contra bad
  refine (d.step h hb ha ?_).elim maximal
  have lim : Tendsto (fun i => goal a + 3/(f i).H) U.f (𝓝 (goal a)) := by
    simpa using (tendsto_const_nhds (x := goal a)).add (f.lim_H.const_div_atTop 3)
  filter_upwards [Ultrafilter.eventually_not.mpr bad, lim.eventually (ge_mem_nhds hr)]
    with i hi ri using ri.trans (le_of_not_ge hi)

end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
