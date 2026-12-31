module

public import OAI.NumberTheory.Langlands.RawPP.PPClosure
public import OAI.NumberTheory.Langlands.CutsFinite
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.CutsModel

/-!
# Normal form for generation by predicate subsystems

In a PP system the join of a nonempty family of closed subsystems consists
of direct images of finite intersections, with one input predicate per subsystem.
More basically, a family closed under finite intersections and inverse images
and containing bottom generates by just taking direct images.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RawPP.Closed

open scoped Ac

variable {C : Ac} {S : PP C} {X Y Z : C}

/-- Normal form from a source of predicates. -/
theorem exists_map_of_span (s : ∀ {X}, S.pred X → Prop)
    (ht : ∀ {X}, s (⊤ : S.pred X))
    (hb : ∀ {X}, s (⊥ : S.pred X))
    (hi : ∀ ⦃X⦄ ⦃p q : S.pred X⦄, s p → s q → s (p ⊓ q))
    (hp : ∀ ⦃X Y : C⦄ (f : Mor X Y) ⦃p⦄, s p → s (S.pre f p))
    {x : S.pred X} (hx : (span s).mem x) :
    ∃ (Y : C) (f : Mor Y X) (p : S.pred Y), s p ∧ S.map f p = x := by
  let t {X} (x : S.pred X) := ∃ (Y : C) (f : Mor Y X) (p : S.pred Y), s p ∧ S.map f p = x
  have h {X} {x : S.pred X} (hx : s x) : t x :=
    ⟨_, _, _, hx, S.map_aid x⟩
  have map {X Y : C} (f : Mor X Y) {x} (hx : t x) : t (S.map f x) := by
    obtain ⟨_, g, p, u, rfl⟩ := hx
    exact ⟨_, _, _, u, S.map_seq g f p⟩
  have pre {X Y : C} (f : Mor X Y) {y} (hy : t y) : t (S.pre f y) := by
    obtain ⟨Z, g, p, u, rfl⟩ := hy
    refine ⟨bip X Z, bip.fst, _,
      hi (hp bip.snd u) (hp (bip.desc (-f) g) hb), ?_⟩
    have h (a b : S.model.El Y) : -a + b = 0 ↔ b = a := neg_add_eq_zero.trans eq_comm
    simp [pp_chase, h]
  have aux {X} {x y : S.pred X} (hx : t x) (hy : s y) : t (x ⊓ y) := by
    obtain ⟨_, f, p, u, rfl⟩ := hx
    exact ⟨_, _, _, hi u (hp f hy), S.map_inf_pre f p y⟩
  have meet {X} {x y : S.pred X} (hx : t x) (hy : t y) : t (x ⊓ y) := by
    obtain ⟨_, f, p, u, rfl⟩ := hx
    rw [← S.map_inf_pre, inf_comm]
    exact map f (aux (pre f hy) u)
  let T : S.Closed := {
    mem := t
    top := h ht
    bot := h hb
    map := map
    pre := pre
    inf := meet
    sup := by
      intro X x y hx hy
      have e : S.map (bip.desc (aid X) (aid X)) (S.pre bip.fst x ⊓ S.pre bip.snd y) = x ⊔ y := by
        simp [pp_chase, and_assoc]
      rw [← e]
      exact map _ (meet (pre _ hx) (pre _ hy)) }
  have : span s ≤ T := span_le.mpr fun _ _ => h
  exact this hx

variable {ι : Type*} (U : ι → S.Closed)

/-- Normal form on a nonempty finite set of subsystems. -/
theorem exists_map_inf_finset {s : Finset ι} (hs : s.Nonempty) {x : S.pred X}
    (hx : (⨆ i ∈ s, U i).mem x) :
    ∃ (Y : C) (f : Mor Y X) (p : ι → S.pred Y),
      (∀ i, (U i).mem (p i)) ∧ S.map f (s.inf p) = x := by
  classical
  let t {X} (q : S.pred X) :=
    ∃ p, (∀ i, (U i).mem (p i)) ∧ s.inf p = q
  have ht {X} : t (⊤ : S.pred X) :=
    ⟨fun _ => ⊤, fun i => (U i).top, Finset.inf_const hs _⟩
  have hb {X} : t (⊥ : S.pred X) :=
    ⟨fun _ => ⊥, fun i => (U i).bot, Finset.inf_const hs _⟩
  have hi : ∀ ⦃X⦄ ⦃p q : S.pred X⦄, t p → t q → t (p ⊓ q) := by
    rintro X _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p ⊓ q, fun i => (U i).inf (hp i) (hq i), Finset.inf_inf⟩
  have hp : ∀ ⦃X Y : C⦄ (f : Mor X Y) ⦃p⦄, t p → t (S.pre f p) := by
    rintro X Y f _ ⟨p, h, rfl⟩
    exact ⟨_, fun i => (U i).pre f (h i), (S.pre_finset_inf f s p).symm⟩
  have h : (⨆ i ∈ s, U i) ≤ span t := by
    refine iSup_le fun i => iSup_le fun h X q hq => mem_span ?_
    refine ⟨fun j => if j = i then q else ⊤, ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · subst j; simpa using hq
      · simpa [e] using (U j).top (X := X)
    · refine le_antisymm ((Finset.inf_le h).trans ?_) (Finset.le_inf fun j _ => ?_)
      · simp
      · by_cases h : j = i <;> simp [h]
  obtain ⟨Y, f, _, ⟨p, k, rfl⟩, e⟩ := exists_map_of_span t ht hb hi hp (h hx)
  exact ⟨Y, f, p, k, e⟩

/-- Normal form on any nonempty family of subsystems. -/
theorem exists_map_inf [Nonempty ι] {x : S.pred X} (hx : (⨆ i, U i).mem x) :
    ∃ (s : Finset ι) (Y : C) (f : Mor Y X) (p : ι → S.pred Y),
      s.Nonempty ∧ (∀ i, (U i).mem (p i)) ∧ S.map f (s.inf p) = x := by
  classical
  let V (s : Finset ι) := ⨆ i ∈ s, U i
  have hm : Monotone V := fun _ _ h =>
    iSup_le fun i => iSup_le fun hi => le_iSup₂_of_le i (h hi) le_rfl
  have h : (⨆ i, U i) ≤ ⨆ s, V s :=
    iSup_le fun i => le_iSup_of_le {i} (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl)
  obtain ⟨s, hs⟩ := (mem_iSup_of_directed hm.directed_le).mp (h hx)
  let i := Classical.arbitrary ι
  have ne : (insert i s).Nonempty := ⟨i, Finset.mem_insert_self ..⟩
  obtain ⟨Y, f, p, k⟩ := exists_map_inf_finset U ne (hm (Finset.subset_insert i s) hs)
  exact ⟨_, Y, f, p, ne, k⟩

theorem exists_map_inf_of_sup {V W : S.Closed} {x : S.pred X}
    (hx : (V ⊔ W).mem x) :
    ∃ (Y : C) (f : Mor Y X) (p q : S.pred Y),
      V.mem p ∧ W.mem q ∧ S.map f (p ⊓ q) = x := by
  let v (b : Bool) := if b then V else W
  have h : V ⊔ W ≤ ⨆ b ∈ ({true, false} : Finset Bool), v b :=
    sup_le (le_iSup₂_of_le true (by simp) le_rfl)
      (le_iSup₂_of_le false (by simp) le_rfl)
  obtain ⟨Y, f, p, hp, e⟩ := exists_map_inf_finset v (by simp) (h hx)
  exact ⟨Y, f, p true, p false, hp true, hp false, by simpa using e⟩

end OAI.NumberTheory.Langlands.RawPP.Closed
