module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesRadio
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Coupon

/-!
# Sounding probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open scoped Ac
open Filter
set_option autoImplicit false

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*}

abbrev Plugs (sites : I → Type*) := Set (∀ i, Finset (sites i))

def cutList (T : Set (Σ i, sites i)) (l : ∀ i, Finset (sites i)) :=
  {p ∈ T | p.2 ∈ l p.1}

structure Chimes (c : Capsule C sites) (v : Viewport U) (T : Set (Σ i, sites i)) (h : ℝ)
    (p : Plugs sites) (a : c.aerial.Pic v) : Prop where
  ok : ∀ l ∈ p, c.ListOK U T l
  approx : ∀ ε > 0, ∃ l ∈ p, ∃ b, c.Quote v T h b l ∧ gap a b < ε

variable {c : Capsule C sites} {v : Viewport U} {T T' : Set (Σ i, sites i)}
  {p : Plugs sites} {a : c.aerial.Pic v} {h : ℝ} {l : ∀ i, Finset (sites i)}

lemma ListOK.test (ok : c.ListOK U T l) (hc : c.Valid U) (v : Viewport U) (h : ℝ) :
    (c.book hc v).book.writes (cutList T l) ∧
    (c.sound v).Shows (c.trays v l h) ((c.book hc v).book.take
      ((cutList T l).indicator fun _ => h)) := by
  have e : ∀ᶠ i in U.f, ∀ x, x ∈ l i ↔ (⟨i, x⟩ : Σ i, sites i) ∈ cutList T l :=
    ok.sub.mono fun _ hi x => (and_iff_right_of_imp (hi x)).symm
  have w := (lists_iff hc v).mpr ⟨l, ⟨ok.card, e.mono fun _ hi x => (hi x).mp⟩, e⟩
  exact ⟨w, shows_trays w e h⟩

lemma ListOK.quote (ok : c.ListOK U T l) (hc : c.Valid U) (v : Viewport U) (h : ℝ) :
    ∃ a, c.Quote v T h a l := ⟨_, ok, (ok.test hc v h).2⟩

lemma Chimes.broadcasts {hc : c.Valid U} (r : c.Chimes v T h p a)
    (s : c.Supplied hc v T h a) :
    (c.book hc v).book.Broadcasts T h (cutList T '' p) where
  writes := by
    rintro _ ⟨l, hl, rfl⟩
    exact ((r.ok l hl).test hc v h).1
  hears x played := by
    have le : a ≤ x := by
      by_contra bad
      obtain ⟨l, hl, b, q, lt⟩ := r.approx _ (not_le.mp (mt gap_nonpos.mp bad))
      let y := played _ ⟨l, hl, rfl⟩
      have b' : b ≤ x :=
        (Snapshot.val_injective
          (q.shows.val.symm.trans (q.toListOK.test hc v h).2.val)).le.trans y
      exact lt.not_ge (gap_anti_right b' a)
    exact fun _ w sub => (OrderSheet.covers_sees.mp s w sub).trans le

omit [Serre.Available] in
lemma ListOK.expand (ok : c.ListOK U T l) (sub : T ⊆ T') : c.ListOK U T' l :=
  ⟨ok.card, ok.sub.mono fun _ g x h => sub (g x h)⟩

lemma Chimes.expand (r : c.Chimes v T h p a) (sub : T ⊆ T') : c.Chimes v T' h p a where
  ok l hl := (r.ok l hl).expand sub
  approx ε he := by
    obtain ⟨l, hl, b, q, lt⟩ := r.approx ε he
    exact ⟨l, hl, b, ⟨q.toListOK.expand sub, q.shows⟩, lt⟩

lemma Chimes.union {J : Type*} {p : J → Plugs sites} {a : J → c.aerial.Pic v}
    {x : c.aerial.Pic v} (r : ∀ j, c.Chimes v T h (p j) (a j))
    (lim : ∀ ε > 0, ∃ j, gap x (a j) < ε) :
    c.Chimes v T h (⋃ j, p j) x where
  ok l hl := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hl
    exact (r j).ok l hj
  approx ε he := by
    obtain ⟨j, hj⟩ := lim _ (half_pos he)
    obtain ⟨l, hl, b, q, lt⟩ := (r j).approx _ (half_pos he)
    exact ⟨l, Set.mem_iUnion.mpr ⟨j, hl⟩, b, q, (gap_triangle ..).trans_lt
      ((add_lt_add hj lt).trans_eq (add_halves _))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
