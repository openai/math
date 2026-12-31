module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Codes with infinitely many coordinates

Elementary auxiliary API for the elliptic mirror simulation in Alignment.
A Tape is an object encoding a string at possibly infinitely many coordinates,
subject to detection at a finite subset. We use this e.g. for all the
section values along one curve. This file: basic coding and restricting by
individual cuts.

We work in a preorder rather than identifying tapes yielding the same set of
strings; this is convenient for tracking the object encoding the string through
transformations. Importantly an infinite conjunction of conditions must be
understood categorically (need not commute with the concrete realization).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac

variable {C : Ac} [Abel C]

/-- A finite-observable code. -/
structure Tape (ι : Type*) (X : C) where
  src : C
  val : ι → Mor src X
  detect : ∃ D : Finset ι, ∀ a b : El src, (∀ i ∈ D, val i a = val i b) → a = b

namespace Tape

variable {ι : Type*} {X Y Z : C} (T : Tape ι X)

def read (a : El T.src) (i : ι) : El X := T.val i a

instance : Membership (ι → El X) (Tape ι X) := ⟨fun T f ↦ ∃ a, T.read a = f⟩

theorem mem_iff {f : ι → El X} : f ∈ T ↔ ∃ a, T.read a = f := .rfl

theorem read_injective : Function.Injective T.read := by
  intro a b h
  obtain ⟨D, hD⟩ := T.detect
  exact hD a b fun i _ ↦ congrFun h i

@[simp] theorem read_mem (a) : T.read a ∈ T := ⟨a, rfl⟩

instance : Preorder (Tape ι X) where
  le S T := ∀ ⦃f⦄, f ∈ S → f ∈ T
  le_refl _ _ := id
  le_trans _ _ _ h k _ := fun a => k (h a)

@[simp] theorem read_zero : T.read 0 = 0 := funext fun _ => Mor.map_zero _
@[simp] theorem read_add (a b) : T.read (a + b) = T.read a + T.read b :=
  funext fun _ => Mor.map_add ..
@[simp] theorem read_neg (a) : T.read (-a) = -T.read a := funext fun _ => Mor.map_neg ..
@[simp] theorem read_sub (a b) : T.read (a - b) = T.read a - T.read b := funext fun _ =>
  Mor.map_sub ..

@[simp] theorem zero_mem : (0 : ι → El X) ∈ T := ⟨0, T.read_zero⟩

theorem add_mem {f g} (hf : f ∈ T) (hg : g ∈ T) : f + g ∈ T := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨_, T.read_add a b⟩

theorem sub_mem {f g} (hf : f ∈ T) (hg : g ∈ T) : f - g ∈ T := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨_, T.read_sub a b⟩

/-- Decode a family of words into the tape. -/
theorem decode (f : ι → Mor Y X) (h : ∀ y, (fun i => f i y) ∈ T) :
    ∃ g : Mor Y T.src, ∀ y i, T.val i (g y) = f i y := by
  obtain ⟨D, hD⟩ := T.detect
  let m := bipro.lift (fun i : D => T.val i)
  let n := bipro.lift (fun i : D => f i)
  have hm : m.Monic := by
    intro a b he
    simp only [m, bipro.lift_apply] at he
    exact hD a b fun i hi => congrFun (bipro.tuple_injective he) ⟨i, hi⟩
  have lift (y) : ∃ a, T.read a = (fun i => f i y) ∧ m a = n y := by
    obtain ⟨a, ha⟩ := h y
    refine ⟨a, ha, ?_⟩
    simp only [m, n, bipro.lift_apply]
    exact congrArg bipro.tuple (funext fun i => congrFun ha i.val)
  have : n.range ≤ m.range := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, -, he⟩ := lift y
    exact ⟨a, he⟩
  obtain ⟨g, hg⟩ := hm.exists_lift n this
  refine ⟨g, fun y i => ?_⟩
  obtain ⟨a, ha, he⟩ := lift y
  rw [← hg, Mor.seq_apply] at he
  rw [← hm he]
  exact congrFun ha i

variable {T} {S : Tape ι X}

theorem decode_le (h : S ≤ T) :
    ∃ f : Mor S.src T.src, f.Monic ∧ ∀ x, T.read (f x) = S.read x := by
  obtain ⟨f, hf⟩ := T.decode S.val (fun y => h (S.read_mem y))
  have e x : T.read (f x) = S.read x := funext (hf x)
  refine ⟨f, fun a b he => S.read_injective ?_, e⟩
  rw [← e, he, e]

section

variable [Measured C]

def mass (T : Tape ι X) : ℝ := len C T.src

theorem mass_nonneg (T : Tape ι X) : 0 ≤ T.mass := (len C).nonneg _

theorem mass_le (h : S ≤ T) : S.mass ≤ T.mass := by
  obtain ⟨_, hm, _⟩ := decode_le h
  exact (len C).monic_le hm

theorem le_of_mass (h : S ≤ T) (m : T.mass ≤ S.mass) : T ≤ S := by
  obtain ⟨f, hm, hf⟩ := decode_le h
  have he := (len_faithful C).epic_of_rk ((len C).rk_monic hm |>.trans
    ((mass_le h).antisymm m))
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := he y
  rw [hf]
  exact read_mem ..

end

def cut (T : Tape ι X) (P : Sb T.src) : Tape ι X where
  src := P.obj
  val i := P.incl ≫ₐ T.val i
  detect := by
    obtain ⟨D, hD⟩ := T.detect
    exact ⟨D, fun a b h => P.incl_monic (hD _ _ (by simpa using h))⟩

theorem read_cut (T : Tape ι X) (P : Sb T.src) (a) :
    (T.cut P).read a = T.read (P.incl a) := funext fun _ => Mor.seq_apply ..

theorem mem_cut {P : Sb T.src} {f} :
    f ∈ T.cut P ↔ ∃ a ∈ P, T.read a = f := by
  rw [mem_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, P.incl_mem y, (read_cut ..).symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y, rfl⟩ := Sb.mem_iff.mp ha
    exact ⟨y, read_cut ..⟩

@[simp] theorem read_mem_cut {P : Sb T.src} {a} : T.read a ∈ T.cut P ↔ a ∈ P := by
  rw [mem_cut]
  simp [T.read_injective.eq_iff]

theorem cut_le (T : Tape ι X) (P) : T.cut P ≤ T := by
  intro f hf
  obtain ⟨a, -, rfl⟩ := mem_cut.mp hf
  exact read_mem ..

theorem cut_mass [Measured C] (T : Tape ι X) (P) : (T.cut P).mass = rk P := rfl

@[simp] theorem cut_le_cut {P Q : Sb T.src} : T.cut P ≤ T.cut Q ↔ P ≤ Q := by
  refine ⟨fun h a ha => read_mem_cut.mp (h (read_mem_cut.mpr ha)), ?_⟩
  intro h f hf
  obtain ⟨a, ha, rfl⟩ := mem_cut.mp hf
  exact read_mem_cut.mpr (h ha)

theorem exists_cut (h : S ≤ T) : ∃ P, S ≤ T.cut P ∧ T.cut P ≤ S := by
  obtain ⟨f, _, hf⟩ := decode_le h
  refine ⟨f.range, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact mem_cut.mpr ⟨f a, ⟨a, rfl⟩, hf a⟩
  · intro g hg
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := mem_cut.mp hg
    rw [hf]
    exact read_mem ..

def image (T : Tape ι X) (i : ι) : Sb X := (T.val i).range

theorem value_mem {f} (hf : f ∈ T) (i : ι) : f i ∈ T.image i := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨a, rfl⟩

theorem mem_image {i x} : x ∈ T.image i ↔ ∃ f ∈ T, f i = x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, T.read_mem a, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact value_mem hf i

theorem image_mono (i) (h : S ≤ T) : S.image i ≤ T.image i := by
  rintro _ ⟨a, rfl⟩
  exact value_mem (h (read_mem ..)) i

/-- Impose one extra value condition. -/
def test (T : Tape ι X) (i : ι) (A : Sb X) : Tape ι X :=
  T.cut ((T.val i).pull A)

@[simp] theorem mem_test {i A f} : f ∈ T.test i A ↔ f ∈ T ∧ f i ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_cut.mp h
    exact ⟨T.read_mem a, ha⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    exact mem_cut.mpr ⟨a, ha, rfl⟩

theorem test_le (T : Tape ι X) (i A) : T.test i A ≤ T := cut_le ..

section

variable [Measured C] [LengthComplete C] {κ : Type*}

/-- Impose an arbitrary family of value conditions. -/
def tests (T : Tape ι X) (i : κ → ι) (A : κ → Sb X) : Tape ι X :=
  T.cut (⨅ k, (T.val (i k)).pull (A k))

theorem tests_le (T : Tape ι X) (i : κ → ι) (A) : T.tests i A ≤ T := cut_le ..

theorem tests_le_test (T : Tape ι X) (i : κ → ι) (A k) :
    T.tests i A ≤ T.test (i k) (A k) :=
  cut_le_cut.mpr (iInf_le _ k)

theorem mem_of_tests {i : κ → ι} {A f} (h : f ∈ T.tests i A) (k) :
    f (i k) ∈ A k := (mem_test.mp (tests_le_test T i A k h)).2

theorem le_tests_iff (i : κ → ι) (A) :
    S ≤ T.tests i A ↔ ∀ f ∈ S, f ∈ T ∧ ∀ k, f (i k) ∈ A k := by
  constructor
  · exact fun h _ hf => ⟨tests_le _ i A (h hf), mem_of_tests (h hf)⟩
  · intro h
    obtain ⟨P, hp, ph⟩ := exists_cut (S := S) (T := T) (fun _ hf => (h _ hf).1)
    exact hp.trans (cut_le_cut.mpr <| le_iInf fun k _ ha =>
      (h _ (ph (read_mem_cut.mpr ha))).2 k)

end

end Tape

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
