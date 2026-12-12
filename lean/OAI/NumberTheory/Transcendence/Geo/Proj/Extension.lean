module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.Reg
public import Mathlib.Topology.QuasiSeparated

/-!
# A local-to-global extension lemma

On a qcqs open, suppose that on sufficiently small qc opens the restriction of
sections to the part lying in `D` is bijective after passing to the colimit over
"multiplication by f" (application of a fixed stalkwise family of transition
maps, possibly changing the sheaf between stages). Then the same holds globally.

Used with quasi-coherent modules and their twists by powers of a line bundle,
transition maps multiplication by a section of that line, and `D` its nonvanishing
set.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {A : X → Type*}

structure TwistExtension (a : ℕ → TopSheets A) (f : ℕ → ∀ x, A x → A x) (U D : Set X) :
    Prop where
  inj {k : ℕ} {s t : ∀ x, A x} :
    (a k).RegOn U s → (a k).RegOn U t → (∀ x ∈ U ∩ D, s x = t x) →
    ∃ n, ∀ x ∈ U, f n x (s x) = f n x (t x)
  surj {k : ℕ} {s : ∀ x, A x} :
    (a k).RegOn (U ∩ D) s →
    ∃ n t, (a (n + k)).RegOn U t ∧ ∀ x ∈ U ∩ D, t x = f n x (s x)

theorem compactOpenInduction {U : Set X} (hc : IsCompact U)
    (p : Set X → Prop) (he : p ∅)
    (hu : ∀ V W : Set X, IsOpen V → IsOpen W → IsCompact V → IsCompact W →
      V ⊆ U → W ⊆ U → p V → p W → p (V ∪ W))
    (hl : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ U ∧ x ∈ V ∧ p V) : p U := by
  suffices ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ U ∧ p V ∧ U ⊆ V by
    obtain ⟨V, -, -, h₁, hp, h₂⟩ := this
    rwa [Set.Subset.antisymm h₂ h₁]
  refine hc.induction_on
    (p := fun T => ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ U ∧ p V ∧ T ⊆ V)
    ⟨∅, isOpen_empty, isCompact_empty, Set.empty_subset _, he, le_rfl⟩
    ?_ ?_ ?_
  · rintro _ _ sub ⟨_, ho, h, hi, hp, hi'⟩
    exact ⟨_, ho, h, hi, hp, sub.trans hi'⟩
  · rintro _ _ ⟨_, o, c, i, hp, j⟩ ⟨_, o', c', i', hp', j'⟩
    exact ⟨_, o.union o', c.union c', Set.union_subset i i',
      hu _ _ o o' c c' i i' hp hp', Set.union_subset_union j j'⟩
  · intro x hx
    obtain ⟨V, o, c, i, m, hp⟩ := hl x hx
    exact ⟨V, mem_nhdsWithin_of_mem_nhds <| o.mem_nhds m, _, o, c, i, hp, le_rfl⟩

namespace TwistExtension

variable {a : ℕ → TopSheets A} {f : ℕ → ∀ x, A x → A x} {U D : Set X}

def Ext (a : ℕ → TopSheets A) (f : ℕ → ∀ x, A x → A x) (k : ℕ)
    (s : ∀ x, A x) (D V : Set X) (n : ℕ) : Prop :=
  ∃ t, (a (n + k)).RegOn V t ∧ ∀ x ∈ V ∩ D, t x = f n x (s x)

theorem of_loc (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    (comp : ∀ m n x z, f (m + n) x z = f m x (f n x z))
    (reg : ∀ n k, ∀ x ∈ U, ∀ s, (a k).RegAt x s →
      (a (n + k)).RegAt x (fun y => f n y (s y)))
    (loc : ∀ W : Set X, IsOpen W → W ⊆ U →
      ∀ x ∈ W, ∃ V : Set X, IsOpen V ∧ IsCompact V ∧
        V ⊆ W ∧ x ∈ V ∧ TwistExtension a f V D) :
    TwistExtension a f U D := by
  have inj {V : Set X} (o : IsOpen V) (c : IsCompact V) (i : V ⊆ U)
      {k : ℕ} {s t : ∀ x, A x} (h₁ : (a k).RegOn V s) (h₂ : (a k).RegOn V t)
      (e : ∀ x ∈ V ∩ D, s x = t x) :
      ∃ n, ∀ x ∈ V, f n x (s x) = f n x (t x) := by
    refine compactOpenInduction c (fun W => ∃ n, ∀ x ∈ W, f n x (s x) = f n x (t x))
      ⟨0, fun _ h => h.elim⟩ ?_ ?_
    · rintro _ _ _ _ _ _ _ _ ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨m + n, ?_⟩
      rintro x (h | h)
      · rw [add_comm, comp, comp, hm x h]
      · rw [comp, comp, hn x h]
    · intro x hx
      obtain ⟨W, o', c', i', m, h⟩ := loc _ o i x hx
      exact ⟨W, o', c', i', m, h.inj (h₁.mono i') (h₂.mono i')
        (fun y hy => e y ⟨i' hy.1, hy.2⟩)⟩
  refine ⟨fun hh => inj ho hc le_rfl hh, ?_⟩
  intro k s hs'
  let P := Ext a f k s D
  have shift {V} (i : V ⊆ U) {m} (h : P V m) (n) : P V (n + m) := by
    obtain ⟨t, ht, e⟩ := h
    refine ⟨fun x => f n x (t x), ?_, fun x hx => ?_⟩
    · rw [add_assoc]
      exact fun x hx => reg n _ x (i hx) _ (ht hx)
    · rw [comp, ← e x hx]
  refine compactOpenInduction hc (fun V => ∃ m, P V m)
    ⟨0, s, fun _ h => h.elim, fun _ h => h.1.elim⟩ ?_ ?_
  swap
  · intro x hx
    obtain ⟨V, o, c, i, m, h⟩ := loc _ ho le_rfl x hx
    exact ⟨V, o, c, i, m, h.surj (hs'.mono (Set.inter_subset_inter_left _ i))⟩
  rintro V W o o' c c' i i' ⟨m, hm⟩ ⟨n, hn⟩
  obtain ⟨t, ht, et⟩ := shift i hm n
  obtain ⟨u, hu, eu⟩ : P W (n + m) := add_comm m n ▸ shift i' hn m
  obtain ⟨j, hj⟩ := inj (o.inter o') (hs _ _ i o c i' o' c')
    (Set.inter_subset_left.trans i)
    (ht.mono Set.inter_subset_left) (hu.mono Set.inter_subset_right)
    (fun x h => (et x ⟨h.1.1, h.2⟩).trans (eu x ⟨h.1.2, h.2⟩).symm)
  classical
  let v x := if x ∈ V then f j x (t x) else f j x (u x)
  have vt x (h : x ∈ V) : f j x (t x) = v x := (ite_eq_left h).symm
  have vu x (h : x ∈ W) : f j x (u x) = v x := by
    by_cases hx : x ∈ V
    · rw [← vt x hx, hj x ⟨hx, h⟩]
    · exact (ite_eq_right hx).symm
  refine ⟨j + (n + m), v, ?_, ?_⟩
  · rw [add_assoc]
    rintro x (h | h)
    · exact (reg j _ x (i h) _ (ht h)).congr
        (Filter.mem_of_superset (o.mem_nhds h) fun y hy => vt y hy)
    · exact (reg j _ x (i' h) _ (hu h)).congr
        (Filter.mem_of_superset (o'.mem_nhds h) fun y hy => vu y hy)
  · rintro x ⟨h | h, hD⟩
    · rw [← vt x h, et x ⟨h,hD⟩, comp j (n + m)]
    · rw [← vu x h, eu x ⟨h,hD⟩, comp j (n + m)]

end TwistExtension

end OAI.NumberTheory.Transcendence
