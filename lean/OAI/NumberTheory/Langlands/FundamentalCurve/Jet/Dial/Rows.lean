module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Working with rows (finite biproducts with ambient object as parameter)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {ι : Type} [Fintype ι] {C D : Ac.{0}} {X Y Z : ι → C} {S T U : C}

/-- Row placement and readout, i.e. biproduct coordinates for `S`. -/
structure Rows (X : ι → C) (S : C) where
  incl (i) : Mor (X i) S
  proj (i) : Mor S (X i)
  diag (i) : incl i ≫ₐ proj i = aid _
  off {i j} : i ≠ j → incl i ≫ₐ proj j = 0
  total : ∑ i, proj i ≫ₐ incl i = aid _

namespace Rows

def std (X : ι → C) : Rows X (bipro X) where
  incl := bipro.incl X
  proj := bipro.proj X
  diag := bipro.incl_proj X
  off := bipro.incl_proj_ne X
  total := bipro.total X

variable (s : Rows X S) (t : Rows Y T) (u : Rows Z U)

def map (F : AF C D) : Rows (fun i => F (X i)) (F S) where
  incl i := F.map (s.incl i)
  proj i := F.map (s.proj i)
  diag i := by rw [← AF.map_seq, s.diag, F.map_aid]
  off h := by rw [← AF.map_seq, s.off h, F.map_zero]
  total := by simp only [← AF.map_seq, ← AF.map_sum, s.total, AF.map_aid]

def reindex (e : ∀ i, IsoA (Y i) (X i)) : Rows Y S where
  incl i := (e i).hom ≫ₐ s.incl i
  proj i := s.proj i ≫ₐ (e i).inv
  diag i := by rw [Mor.seq_assoc, ← Mor.seq_assoc (s.incl i), s.diag]; simp
  off h := by rw [Mor.seq_assoc, ← Mor.seq_assoc (s.incl _), s.off h]; simp
  total := by simpa using s.total

lemma ext_out {f g : Mor S T} (h : ∀ i, s.incl i ≫ₐ f = s.incl i ≫ₐ g) :
    f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← s.total, Mor.sum_seq, Mor.sum_seq]
  simp only [Mor.seq_assoc, h]

/-- Rowwise arrow. -/
def Has (f : ∀ i, Mor (X i) (Y i)) (g : Mor S T) : Prop :=
  ∀ i, s.incl i ≫ₐ g = f i ≫ₐ t.incl i

def build (f : ∀ i, Mor (X i) (Y i)) : Mor S T :=
  ∑ i, s.proj i ≫ₐ f i ≫ₐ t.incl i

lemma has_build (f) : s.Has t f (s.build t f) := by
  intro i
  rw [build, Mor.seq_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Mor.seq_assoc, s.diag, Mor.aid_seq]
  intro j _ ne
  rw [← Mor.seq_assoc, s.off ne.symm, Mor.zero_seq]

lemma has_aid : s.Has s (fun _ => aid _) (aid _) :=
  fun _ => by rw [Mor.aid_seq, Mor.seq_aid]

namespace Has

variable {s t u} {f : ∀ i, Mor (X i) (Y i)} {g : Mor S T} (h : s.Has t f g)
include h

lemma uniq {g'} (h' : s.Has t f g') : g = g' :=
  s.ext_out fun i => by rw [h i, h' i]

lemma seq {f' g'} (h' : t.Has u f' g') :
    s.Has u (fun i => f i ≫ₐ f' i) (g ≫ₐ g') :=
  fun i => by rw [← Mor.seq_assoc, h i, Mor.seq_assoc, h' i, Mor.seq_assoc]

lemma map (F : AF C D) :
    (s.map F).Has (t.map F) (fun i => F.map (f i)) (F.map g) := by
  intro i
  simpa [Rows.map] using congrArg F.map (h i)

lemma proj (i) : g ≫ₐ t.proj i = s.proj i ≫ₐ f i := by
  apply s.ext_out
  intro j
  rw [← Mor.seq_assoc (s.incl j) g, h j, Mor.seq_assoc,
    ← Mor.seq_assoc (s.incl j)]
  by_cases e : j = i
  · subst j
    rw [t.diag, s.diag, Mor.seq_aid, Mor.aid_seq]
  rw [s.off e, t.off e, Mor.seq_zero, Mor.zero_seq]

lemma zero (e : ∀ i, f i = 0) : g = 0 :=
  s.ext_out fun i => by rw [h i, e, Mor.zero_seq, Mor.seq_zero]

end Has

end Rows

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
