module

public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Pulling back a short exact sequence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {A B Y X W : C} {f : Mor A B} {g : Mor B Y}
  {v : Mor X Y} {i : Mor A W} {q : Mor W X} {m : Mor W B}

/-- Pullback of a short exact sequence along an arrow to its last term.

```
      i     q
  A --> W --> X
  |     |     |
  |     m     v
  |     |     |
  A --> B --> Y
      f     g
```
-/
structure ShortPull (f : Mor A B) (g : Mor B Y) (v : Mor X Y)
    (i : Mor A W) (q : Mor W X) (m : Mor W B) : Prop where
  base : ShortExactA f g
  top : ShortExactA i q
  left : i ≫ₐ m = f
  right : q ≫ₐ v = m ≫ₐ g

namespace ShortPull

variable (h : ShortPull f g v i q m)
include h

theorem comm (w) : v (q w) = g (m w) := by
  rw [← Mor.seq_apply, h.right, Mor.seq_apply]

theorem exists_of_eq (x b) (e : v x = g b) : ∃ w, q w = x ∧ m w = b := by
  obtain ⟨w, rfl⟩ := h.top.epic x
  have : g (b - m w) = 0 := by rw [Mor.map_sub, ← h.comm, e, sub_self]
  obtain ⟨a, ha⟩ := (h.base.exact _).mp this
  refine ⟨i a + w, ?_, ?_⟩
  · rw [Mor.map_add, (h.top.exact _).mpr ⟨_,rfl⟩, zero_add]
  · rw [Mor.map_add, ← Mor.seq_apply, h.left, ha, sub_add_cancel]

theorem ext {w w' : El W} (e : q w = q w') (e' : m w = m w') : w = w' := by
  obtain ⟨a, ha⟩ := (h.top.exact (w - w')).mp (by rw [Mor.map_sub, e, sub_self])
  have h0 : a = 0 := h.base.monic (by
    rw [Mor.map_zero, ← h.left, Mor.seq_apply, ha, Mor.map_sub, e', sub_self])
  exact sub_eq_zero.mp (by rw [← ha, h0, Mor.map_zero])

theorem lift {T : C} (x : Mor T X) (b : Mor T B) (e : x ≫ₐ v = b ≫ₐ g) :
    ∃ w, w ≫ₐ q = x ∧ w ≫ₐ m = b := by
  have ho : (bip.lift q m).Monic := fun _ _ k => h.ext
    (by simpa using congrArg (bip.fst.act ·) k)
    (by simpa using congrArg (bip.snd.act ·) k)
  have hr : (bip.lift x b).range ≤ (bip.lift q m).range := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨w,hw,hw'⟩ := h.exists_of_eq (x t) (b t) (by rw [← Mor.seq_apply, e, Mor.seq_apply])
    exact ⟨w, by simp [hw, hw']⟩
  obtain ⟨w,hw⟩ := ho.exists_lift _ hr
  exact ⟨w, by simpa using congrArg (· ≫ₐ bip.fst) hw, by simpa using congrArg (· ≫ₐ bip.snd) hw⟩

theorem monic (hv : v.Monic) : m.Monic := fun _ _ k =>
  h.ext (hv (by rw [h.comm, k, h.comm])) k

theorem epic (hv : v.Epic) : m.Epic := fun b =>
  let ⟨_, e⟩ := hv (g b)
  let ⟨w, _, hw⟩ := h.exists_of_eq _ b e
  ⟨w, hw⟩

theorem short {Z : C} {k : Mor Y Z} (he : ShortExactA v k) :
    ShortExactA m (g ≫ₐ k) where
  monic := h.monic he.monic
  exact b := by
    rw [Mor.seq_apply, he.exact]
    constructor
    · rintro ⟨x,e⟩
      obtain ⟨w, -, hw⟩ := h.exists_of_eq x b e
      exact ⟨_,hw⟩
    · rintro ⟨w,rfl⟩
      exact ⟨_,h.comm _⟩
  epic := h.base.epic.seq he.epic

theorem monic_base (hm : m.Monic) : v.Monic := by
  intro x x' e
  obtain ⟨b, hb⟩ := h.base.epic (v x)
  obtain ⟨w,rfl,hw⟩ := h.exists_of_eq _ _ hb.symm
  obtain ⟨w',rfl,hw'⟩ := h.exists_of_eq _ _ (hb.trans e).symm
  rw [hm (hw.trans hw'.symm)]

theorem short_base {Z : C} {k : Mor Y Z} (he : ShortExactA m (g ≫ₐ k)) :
    ShortExactA v k where
  monic := h.monic_base he.monic
  exact y := by
    obtain ⟨b,rfl⟩ := h.base.epic y
    rw [← Mor.seq_apply, he.exact]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨_, h.comm _⟩
    · rintro ⟨x,e⟩
      obtain ⟨w, -, hw⟩ := h.exists_of_eq x b e
      exact ⟨_,hw⟩
  epic := he.epic.of_seq

end ShortPull

theorem ShortExactA.exists_pull (h : ShortExactA f g) (v : Mor X Y) :
    ∃ (W : C) (i : Mor A W) (q : Mor W X) (m : Mor W B), ShortPull f g v i q m := by
  let U := (bip.desc v (-g)).ker
  let q := U.incl ≫ₐ bip.fst
  let m := U.incl ≫ₐ bip.snd
  have mem (z) : z ∈ U ↔ v (bip.fst.act z) = g (bip.snd.act z) := by
    simp [U, ← sub_eq_add_neg, sub_eq_zero]
  have hr : (bip.lift (0 : Mor _ X) f).range ≤ U.incl.range := by
    rw [U.range_incl]
    rintro _ ⟨a,rfl⟩
    rw [mem]
    simp [show g (f a) = 0 from (h.exact _).mpr ⟨_,rfl⟩]
  obtain ⟨i,hi⟩ := U.incl_monic.exists_lift _ hr
  have co (w) : v (q w) = g (m w) := by
    simpa [q,m] using (mem _).mp (U.incl_mem w)
  have l : i ≫ₐ m = f := by rw [← Mor.seq_assoc, hi, bip.lift_snd]
  refine ⟨_,i,q,m,h,⟨?_,?_,?_⟩,l,Mor.ext (by simpa using co)⟩
  · exact Mor.Monic.of_seq (g := m) (l.symm ▸ h.monic)
  · intro w
    constructor
    · intro e
      obtain ⟨a,ha⟩ := (h.exact (m w)).mp (by rw [← co, e, Mor.map_zero])
      refine ⟨a, U.incl_monic ?_⟩
      rw [← Mor.seq_apply, hi, bip.lift_apply, Mor.zero_apply, ← e, ha]
      simp [q, m]
    · rintro ⟨a,rfl⟩
      rw [← Mor.seq_apply, ← Mor.seq_assoc, hi, bip.lift_fst, Mor.zero_apply]
  · intro x
    obtain ⟨b,hb⟩ := h.epic (v x)
    have : bip.pair x b ∈ U.incl.range := by simp [mem,hb]
    obtain ⟨w,hw⟩ := this
    exact ⟨w, by simp [q, hw]⟩

end OAI.NumberTheory.Langlands
