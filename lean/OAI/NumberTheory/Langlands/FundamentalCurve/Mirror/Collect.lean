module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Weave
public import OAI.NumberTheory.Langlands.BiproData.BiproBuild

/-! Direct sums of tapes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open BiproData
open scoped Ac

variable {C : Ac} [Abel C]
variable {ι I : Type*} [Fintype I] {Y : I → C} {X : C} (D : On Y X)

namespace Fold

omit [Abel C] in
lemma total : ∑ i, D.proj i ≫ₐ D.incl i = aid X := D.data.total

def tuple (x : ∀ i, El (Y i)) := ∑ i, D.incl i (x i)

@[simp] lemma tuple_proj (x : El X) : tuple D (fun i => D.proj i x) = x := by
  simpa [tuple] using Mor.congr (total D) x

lemma ext {x y : El X} (h : ∀ i, D.proj i x = D.proj i y) : x = y := by
  rw [← tuple_proj D x, ← tuple_proj D y]
  simp_rw [h]

@[simp] lemma proj_tuple (x : ∀ i, El (Y i)) (i) : D.proj i (tuple D x) = x i := by
  simp only [tuple, Mor.map_sum, ← Mor.seq_apply]
  rw [Finset.sum_eq_single i, D.diag, Mor.aid_apply]
  · intro j _ h; rw [D.off h]; simp
  · simp

def join {A : C} (f : ∀ i, Mor A (Y i)) := ∑ i, f i ≫ₐ D.incl i

lemma join_apply {A : C} (f : ∀ i, Mor A (Y i)) (x) :
    join D f x = tuple D (fun i => f i x) := by simp [join, tuple]

end Fold


namespace Tape

open Fold

variable (T : ∀ i, Tape ι (Y i))

def collect : Tape ι X where
  src := bipro (fun i => (T i).src)
  val s := join D (fun i => bipro.proj _ i ≫ₐ (T i).val s)
  detect := by
    classical
    choose F hF using fun i => (T i).detect
    exact ⟨Finset.univ.biUnion F, fun x y h => bipro.el_ext (fun i => hF i _ _ fun s hs => by
      simpa [join_apply] using congrArg (D.proj i).act (h s
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs⟩)))⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma read_collect (x s) :
    (collect D T).read x s = tuple D
      (fun i => (T i).read (bipro.proj (fun i => (T i).src) i x) s) := by
  simp [collect, read, join_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma mem_collect {f} : f ∈ collect D T ↔ ∀ i, (fun s => D.proj i (f s)) ∈ T i := by
  constructor
  · rintro ⟨x, rfl⟩ i
    simp [read_collect]
  · intro h
    choose x hx using fun i => h i
    exact ⟨bipro.tuple x, by ext; simp [read_collect, hx]⟩

lemma mass_collect [Measured C] : (collect D T).mass = ∑ i, (T i).mass :=
  (len C).apply_bipro _

variable {D T}

lemma incl_collect {i f} (h : f ∈ T i) :
    (fun s => D.incl i (f s)) ∈ collect D T := by
  rw [mem_collect]
  intro j
  simp only [← Mor.seq_apply]
  obtain rfl|hne := eq_or_ne i j
  · simpa [D.diag]
  · rw [D.off hne]
    simp; exact zero_mem _

lemma proj_collect {f} (h : f ∈ collect D T) (i) :
    (fun s => D.proj i (f s)) ∈ T i := (mem_collect D T).mp h i

lemma tuple_collect {f : ∀ i, ι → El (Y i)} (h : ∀ i, f i ∈ T i) :
    (fun s => tuple D (fun i => f i s)) ∈ collect D T := by simpa [mem_collect]

lemma has.incl_collect {A : C} {i} {f : ι → Mor A (Y i)} (h : (T i).has f) :
    (collect D T).has (fun s => f s ≫ₐ D.incl i) := fun x => by
  simp only [Mor.seq_apply]
  exact Tape.incl_collect (h x)

lemma has.proj_collect {A : C} {f : ι → Mor A X} (h : (collect D T).has f) (i) :
    (T i).has (fun s => f s ≫ₐ D.proj i) := fun x => by
  simp only [Mor.seq_apply]
  exact Tape.proj_collect (h x) i

end Tape

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
