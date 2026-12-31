module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Radius
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Lounge

/-!
Speed-enrichment of the mint points in a Gem.
The interface separates:
* `Candle`: valuation/point qualification;
* `Earns`: residence at full toll charge for any depth;
* `Coffer`: a Gem and its extra speeds.

Speed parameter indexed by rational ratio `Lift` slightly over 1, so
the mint balls have the two-sided radius comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

abbrev Lift := Set.Ioo (1 : ℚ) 2
abbrev slack (u : Lift) : ℝ := u.1

lemma one_lt_slack (u : Lift) : 1 < slack u := by exact_mod_cast u.2.1
lemma slack_lt_two (u : Lift) : slack u < 2 := by exact_mod_cast u.2.2

lemma slim_lift {μ : ℝ} (h : 1 < μ) : ∃ u : Lift, slack u ≤ μ := by
  obtain ⟨q,hq,h'⟩ := exists_rat_btwn (lt_min h (by norm_num : (1:ℝ) < 2))
  have h₂ : (q:ℝ) < 2 := (lt_min_iff.mp h').2
  exact ⟨⟨q,by exact_mod_cast hq,by exact_mod_cast h₂⟩,(lt_min_iff.mp h').1.le⟩

structure Stiff (g : Rise l Unit) (w : S.clock.Panel → ℝ) : Prop where
  native : S.clock.Native p ((g.y ()).order false) w
  rational : ∃ q : S.clock.Panel → ℚ, w = fun i => (q i : ℝ)
  one_le (i) : 1 ≤ w i

structure Thrum (g : Rise l Unit) where
  w : Lift → S.clock.Panel → ℝ
  stiff (u) : Stiff g (w u)
  small (u i) : w u i ≤ slack u

private theorem weight_order {α : Type} (r : List α) (hn : r.Nodup)
    {μ : ℚ} (h : 1 < μ) :
    ∃ q : α → ℚ, (∀ i, q i ∈ Set.Icc 1 μ) ∧ r.Pairwise (fun i j => q j < q i) := by
  classical
  induction r generalizing μ with
  | nil => exact ⟨fun _ => 1, fun _ => ⟨le_rfl,h.le⟩, .nil⟩
  | cons a r ih =>
    obtain ⟨ha,hr⟩ := List.nodup_cons.mp hn
    obtain ⟨v,hv,h'⟩ := exists_between h
    obtain ⟨q,hq,rq⟩ := ih hr hv
    let f (i) := if i = a then μ else q i
    have fu (i) (hi : i ∈ r) : f i = q i :=
      ite_eq_right (by rintro rfl; exact ha hi)
    refine ⟨f, ?_, List.pairwise_cons.mpr ⟨?_,?_⟩⟩
    · intro i
      dsimp [f]
      split
      · exact ⟨h.le,le_rfl⟩
      · exact ⟨(hq i).1,(hq i).2.trans h'.le⟩
    · intro i hi
      rw [fu i hi, show f a = μ by simp [f]]
      exact (hq i).2.trans_lt h'
    · refine rq.imp_of_mem ?_
      intro i j hi hj h
      rwa [fu i hi, fu j hj]

theorem thrum_exists (g : Rise l Unit) : Nonempty (Thrum g) := by
  choose q hq rq using fun u : Lift => weight_order _ ((g.y ()).nodup false) u.2.1
  let Q (u) : S.clock.Panel → ℚ := Sum.elim (q u) (fun _ => 1)
  let w (u i) : ℝ := Q u i

  have bounds (u i) : 1 ≤ w u i ∧ w u i ≤ slack u := by
    have h : 1 ≤ Q u i ∧ Q u i ≤ u.1 := by
      cases i with
      | inl i => exact hq u i
      | inr _ => exact ⟨le_rfl,u.2.1.le⟩
    dsimp [w,slack]
    exact_mod_cast h
  refine ⟨⟨w, fun u => ⟨?_, ⟨Q u,rfl⟩, fun i => (bounds u i).1⟩, fun u i => (bounds u i).2⟩⟩
  refine ⟨fun i => one_pos.trans_le (bounds u i).1, ?_, ?_⟩
  · exact (rq u).imp (fun h => Rat.cast_lt.mpr h)
  · intro i j
    apply (bounds u _).2.trans_lt
    apply (slack_lt_two u).trans_le
    have hp : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.property.two_le
    exact hp.trans (le_mul_of_one_le_right (by positivity) (bounds u _).1)

/-- Pointed mint (before placing on a particular era slot). -/
@[ext]
structure Sprig (g : Rise l Unit) where
  blot : Blot S
  pose : (peak g).String false

variable {g : Rise l Unit}

abbrev Sprig.spot (s : Sprig g) (d : ℝ) := s.blot.spot s.pose d

/-- For upward comparisons, it is enough that this mint is paid
by the toll under test, at the full-depth extreme of the toll. -/
def Earns (toll : ℝ → (peak g).Pair → ℝ) (s : Sprig g) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ x ∈ s.spot D, D ≤ toll D x

lemma Earns.mono {toll toll'} {s : Sprig g} (h : Earns toll s) (le : toll ≤ toll') :
    Earns toll' s :=
  fun D hD x hx => (h D hD x hx).trans (le _ _)

/-- Anchor qualification of a mint. -/
structure Candle (Y : Set (Root g)) (s : Sprig g) : Prop where
  stiff : Stiff g s.blot.w
  lit : ∃ y ∈ Y, s.blot.Reads y ∧ ∃ d > 0, Tags.String.Synch d y s.pose

structure Coffer (g : Rise l Unit) (M : Type) where
  gem : Gem g M
  thrum : Thrum g

namespace Coffer

variable {M : Type} (s : Coffer g M)

abbrev Cut := s.gem.Cut

def mint (j : M × Lift) : Sprig g where
  blot := s.gem.blot j.1 (s.thrum.w j.2)
  pose := s.gem.pose j.1

variable {toll : ℝ → (peak g).Pair → ℝ} {Y : Set (Root g)}

lemma candle (h : s.Cut toll Y) (j) : Candle Y (s.mint j) :=
  ⟨s.thrum.stiff _, h.lit j.1⟩

lemma earns (h : s.Cut toll Y) (j) : Earns toll (s.mint j) := by
  rintro D hD x ⟨hc,hl⟩
  refine h.pays j.1 hD _ hl ?_
  rintro ⟨⟩
  exact contact_inner hc hD.le (s.thrum.stiff j.2).one_le

lemma outer (j) (x : (peak g).Pair) {D} (hD : 0 < D)
    (hl : x.label ∈ s.gem.trace j.1)
    (hx : (fun _ => x.string false) ∈ s.gem.ball j.1 D) :
    x ∈ (s.mint j).spot (D / slack j.2) :=
  ⟨contact_outer (hx ()) hD.le (one_lt_slack _).le (s.thrum.small j.2), hl⟩

end Coffer

lemma Lounge.Admits.coffer {L : Lounge g} {Y} (h : L.Admits Y) (t) :
    ∃ M : Type, Countable M ∧ ∃ s : Coffer g M, s.Cut (L.toll t) Y := by
  obtain ⟨M,hM,a,ha⟩ := h t
  obtain ⟨w⟩ := thrum_exists g
  exact ⟨M,hM,⟨a,w⟩,ha⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
