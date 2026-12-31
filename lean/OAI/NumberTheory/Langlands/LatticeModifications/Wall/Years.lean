module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon

/-!
# Years: tails of valid ages
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set CategoryTheory AG Space Filter

variable {R : Roster}

abbrev Years (S : Shape R) (a l : ℕ) := {q : Eon // q.Valid S a ∧ l ≤ q.l}

namespace Years

variable {S T : Shape R} {a b l m : ℕ}

lemma high_lift : ∀ᶠ q in Eon.high, ∃ r : Years S a l, r.val = q := by
  filter_upwards [Eon.high_valid S a,Eon.high_large l] with q h h'
  exact ⟨⟨q,h,h'.2.2⟩,rfl⟩

lemma exists_ge (q : Eon) : ∃ r : Years S a l, q ≤ r.val :=
  ((Eon.high_ge q).and high_lift).exists.elim fun _ ⟨e,r,er⟩ => ⟨r, er.symm ▸ e⟩

instance : Nonempty (Years S a l) :=
  ⟨(exists_ge default).choose⟩

instance : IsDirectedOrder (Years S a l) where
  directed x y := by
    obtain ⟨q,qx,qy⟩ := exists_ge_ge x.val y.val
    exact (exists_ge q).imp fun _ h => ⟨qx.trans h,qy.trans h⟩

lemma eventually_ge (q : Eon) : ∀ᶠ r : Years S a l in atTop, q ≤ r.val := by
  obtain ⟨r,h⟩ : ∃ r : Years S a l, q ≤ r.val := exists_ge q
  exact (eventually_ge_atTop r).mono fun _ e => h.trans e

lemma eventually_large (n : ℕ) :
    ∀ᶠ r : Years S a l in atTop, n ≤ r.val.t ∧ n ≤ r.val.m ∧ n ≤ r.val.l := by
  obtain ⟨q,qt,qm,ql⟩ := (Eon.high_large n).exists
  exact (eventually_ge q).mono fun _ h => ⟨qt.trans h.1,qm.trans h.2,ql.trans h.3⟩

lemma of_eventually {P : Years S a l → Prop} (h : ∀ᶠ r in atTop, P r) :
    ∀ᶠ q in Eon.high, ∃ r, P r ∧ r.val = q := by
  obtain ⟨x,hx⟩ := eventually_atTop.1 h
  filter_upwards [Eon.high_ge x.val, high_lift (S := S) (a := a) (l := l)]
  rintro q e ⟨r,rfl⟩
  exact ⟨r,hx _ e,rfl⟩

/-- Synchronize both precision indices across two chambers.
After fixing the left year, any sufficiently high raw level on the right works. -/
lemma common {P : Years S a l → Prop} {Q : Years T b m → Prop}
    (h : ∀ᶠ r in atTop, P r) (g : ∀ᶠ r in atTop, Q r) :
    ∃ x, P x ∧ ∀ᶠ n in atTop, ∃ y, Q y ∧
        y.val.t = x.val.t ∧ y.val.m = x.val.m ∧ y.val.l = n := by
  obtain ⟨i,h,g⟩ := ((Eon.high_iff.1 (of_eventually h)).and (Eon.high_iff.1 (of_eventually g))).exists
  obtain ⟨j,h,g⟩ := (h.and g).exists
  obtain ⟨k,x,hx,e⟩ := h.exists
  obtain ⟨n,g⟩ := eventually_atTop.1 g
  refine ⟨x,hx,eventually_atTop.2 ⟨n+1,?_⟩⟩
  rintro (_|r) hr
  · omega
  obtain ⟨y,hy,f⟩ := g r (by omega)
  exact ⟨y,hy,by rw [e,f]; exact ⟨rfl,rfl,rfl⟩⟩

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
