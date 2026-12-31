module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial
public import OAI.NumberTheory.Langlands.LatticeModifications.OrderSheet.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# Capsule coupons and trays of coupons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule


open scoped Ac
open Filter

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*} (c : Capsule C sites) (hc : c.Valid U) (v : Viewport U)

def trays (l : ∀ i, Finset (sites i)) (h : ℝ) (i : I) : Sb (c.bus v i) :=
  (l i).sup fun x => c.item v i x h

abbrev Sold (s : Set (Σ i, sites i)) (h : ℝ) (a : c.aerial.Pic v) :=
  (c.book hc v).book.surface.Forms a (U.sees s) (fun _ => h)

abbrev Supplied (s : Set (Σ i, sites i)) (h : ℝ) (a : c.aerial.Pic v) :=
  (c.book hc v).book.surface.Covers a (U.sees s) (fun _ => h)

structure ListOK (U : UFrame I) (s : Set (Σ i, sites i)) (l : ∀ i, Finset (sites i)) : Prop where
  card : ∃ k, ∀ᶠ i in U.f, (l i).card * c.mass i ≤ k * c.unit i
  sub : ∀ᶠ i in U.f, ∀ x ∈ l i, (⟨i, x⟩ : Σ i, sites i) ∈ s

variable {c hc v}
  {s t : Set (Σ i, sites i)} {a : c.aerial.Pic v} {h : ℝ}
  {l : ∀ i, Finset (sites i)}

variable (c v) in
structure Quote (s : Set (Σ i, sites i)) (h : ℝ) (a : c.aerial.Pic v)
    (l : ∀ i, Finset (sites i)) : Prop extends ListOK c U s l where
  shows : (c.sound v).Shows (c.trays v l h) a

omit [Serre.Available.{u}] in
lemma lists_iff (hc : c.Valid U) (v : Viewport U) :
    (c.book hc v).Writes s ↔
    ∃ l : ∀ i, Finset (sites i), c.ListOK U s l ∧
      ∀ᶠ i in U.f, ∀ x, x ∈ l i ↔ (⟨i, x⟩ : Σ i, sites i) ∈ s := by
  classical
  rw [writes_iff]
  constructor
  · rintro ⟨k, hk⟩
    let good (i : I) (l : Finset (sites i)) :=
      (∀ x, x ∈ l ↔ (⟨i, x⟩ : Σ i, sites i) ∈ s) ∧ l.card * c.mass i ≤ k * c.unit i
    let l (i : I) := Classical.epsilon (good i)
    have h : ∀ᶠ i in U.f, good i (l i) := by
      filter_upwards [hk] with i hi
      apply Classical.epsilon_spec
      obtain ⟨m, e, b⟩ := hi
      refine ⟨m.filter (fun x => ⟨i, x⟩ ∈ s), fun x =>
        Finset.mem_filter.trans (and_iff_right_of_imp (e x)), ?_⟩
      exact le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_filter_le ..)) (c.mass_pos i).le) b
    exact ⟨l, ⟨⟨k, h.mono fun _ hi => hi.2⟩, h.mono fun _ hi x => (hi.1 x).mp⟩,
      h.mono fun _ hi => hi.1⟩
  · rintro ⟨l, ⟨⟨k, hk⟩, -⟩, h⟩
    exact ⟨k, (hk.and h).mono fun i hi => ⟨l i, fun x => (hi.2 x).mpr, hi.1⟩⟩

lemma shows_trays (w : (c.book hc v).Writes s)
    (e : ∀ᶠ i in U.f, ∀ x, x ∈ l i ↔ (⟨i, x⟩ : Σ i, sites i) ∈ s) (h : ℝ) :
    (c.sound v).Shows (c.trays v l h) ((c.book hc v).book.take (s.indicator fun _ => h)) := by
  refine ((c.book hc v).shows_take ((c.book hc v).book.files_tab w h)).congr ?_
  filter_upwards [e] with i hi
  rw [(c.book hc v).basket_eq _ (l i)]
  · exact Finset.sup_congr rfl (fun x hx => congrArg (c.item v i x)
      (Set.indicator_of_mem ((hi x).mp hx) _))
  · intro x hx
    apply (hi x).mpr
    by_contra h
    rw [Set.indicator_of_notMem h] at hx
    exact lt_irrefl _ hx

private lemma Quote.tab (q : c.Quote v s h a l) (hc : c.Valid U) :
    ∃ t ⊆ s, (c.book hc v).Writes t ∧ (c.book hc v).book.take (t.indicator fun _ => h) = a := by
  let t := {x ∈ s | x.2 ∈ l x.1}
  have e : ∀ᶠ i in U.f, ∀ x, x ∈ l i ↔ (⟨i, x⟩ : Σ i, sites i) ∈ t :=
    q.sub.mono fun _ hi x => (and_iff_right_of_imp (hi x)).symm
  have w := (lists_iff hc v).mpr ⟨l, ⟨q.card, e.mono fun _ hi x => (hi x).mp⟩, e⟩
  exact ⟨t, fun _ h => h.1, w, Snapshot.val_injective
    ((shows_trays w e h).val.symm.trans q.shows.val)⟩

lemma Quote.le {b} (q : c.Quote v s h a l) (paid : c.Supplied hc v s h b) : a ≤ b := by
  obtain ⟨_, sub, w, rfl⟩ := q.tab hc
  exact OrderSheet.covers_sees.mp paid w sub

lemma Sold.approx [U.CI] (sold : c.Sold hc v s h a) {ε} (he : 0 < ε) :
    ∃ l b, c.Quote v s h b l ∧ gap a b < ε := by
  obtain ⟨_, sub, w, g⟩ := OrderSheet.reach sold he
  obtain ⟨l, ok, e⟩ := (lists_iff hc v).mp w
  exact ⟨l, _, ⟨⟨ok.card, ok.sub.mono fun _ hi x hx => sub (hi x hx)⟩,
    shows_trays w e h⟩, g⟩

lemma Supplied.sold (paid : c.Supplied hc v s h a)
    (ap : ∀ ε, 0 < ε → ∃ l b, c.Quote v s h b l ∧ gap a b < ε) :
    c.Sold hc v s h a := by
  refine OrderSheet.forms_of_approx paid fun ε he => ?_
  obtain ⟨_, _, q, g⟩ := ap ε he
  obtain ⟨_, sub, w, rfl⟩ := q.tab hc
  exact ⟨_, ⟨_, (c.book hc v).book.files_tab w _,
    OrderSheet.within_tab fun _ hx => ⟨U.sees_mono sub hx, le_rfl⟩, rfl⟩, g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
