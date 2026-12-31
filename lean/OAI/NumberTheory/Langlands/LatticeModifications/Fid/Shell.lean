module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Rich
public import OAI.NumberTheory.Langlands.MorMetric

/-!
# Summable direct sums
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac


variable {H : Heart} {ι : Type*}

/-- A summable biproduct. -/
structure Shell (X : ι → H.C) (Y : H.C) where
  germ (i : ι) : Mor (X i) Y
  leaf (i : ι) : Mor Y (X i)
  diag (i : ι) : germ i ≫ₐ leaf i = aid _
  off {i j : ι} : i ≠ j → germ i ≫ₐ leaf j = 0
  sum : HasSum (fun i => leaf i ≫ₐ germ i) (aid _)

def Around (X : ι → H.C) : Prop :=
  ∃ Y : H.C, len _ Y = (∑' i, len _ (X i)) ∧ Nonempty (Shell X Y)


variable {Y Z T : H.C} {X : ι → H.C}

lemma bound (f : Mor T Y) (g : Mor Y Z) : ‖f ≫ₐ g‖ ≤ len _ Y :=
  ((len _).rk_seq_le_left f g).trans ((len _).rk_le_tgt _)

private lemma pre (f : Mor T Y) {p : ι → Mor Y Z} {g} (h : HasSum p g) :
    HasSum (fun i => f ≫ₐ p i) (f ≫ₐ g) :=
  let r : Mor Y Z →+ Mor T Z := ⟨⟨(f ≫ₐ ·), by simp⟩, Mor.seq_add f⟩
  h.map r (Mor.lipschitzWith_seq.continuous.comp
    (continuous_const.prodMk continuous_id))

private lemma post {p : ι → Mor T Y} {f} (h : HasSum p f) (g : Mor Y Z) :
    HasSum (fun i => p i ≫ₐ g) (f ≫ₐ g) :=
  let r : Mor T Y →+ Mor T Z := ⟨⟨(· ≫ₐ g), by simp⟩, fun _ _ => Mor.add_seq ..⟩
  h.map r (Mor.lipschitzWith_seq.continuous.comp
    (continuous_id.prodMk continuous_const))

namespace Shell

variable [LengthComplete H.C]

lemma product (s : Shell X Y) (summ : Summable fun i => len _ (X i)) :
    Function.Bijective fun (f : Mor Z Y) i => f ≫ₐ s.leaf i := by
  classical
  constructor
  · intro f g h
    have sf (p : Mor Z Y) : HasSum (fun i => (p ≫ₐ s.leaf i) ≫ₐ s.germ i) p := by
      simpa using pre p s.sum
    apply (sf f).unique
    simp_rw [show ∀ i, f ≫ₐ s.leaf i = _ from congrFun h]
    exact sf g
  · intro p
    obtain ⟨f,h⟩ : Summable fun i => p i ≫ₐ s.germ i :=
      summ.of_norm_bounded fun i => bound ..
    refine ⟨f,funext fun i => (post h (s.leaf i)).unique ?_⟩
    convert hasSum_ite_eq i (p i) using 1
    ext j
    by_cases e : j = i
    · subst j
      simp [s.diag]
    simp [s.off e,e]

lemma coproduct (s : Shell X Y) (summ : Summable fun i => len _ (X i)) :
    Function.Bijective fun (f : Mor Y Z) i => s.germ i ≫ₐ f := by
  classical
  constructor
  · intro f g h
    have sf (p : Mor Y Z) : HasSum (fun i => s.leaf i ≫ₐ s.germ i ≫ₐ p) p := by
      simpa using post s.sum p
    apply (sf f).unique
    simp_rw [show ∀ i, s.germ i ≫ₐ f = _ from congrFun h]
    exact sf g
  · intro p
    obtain ⟨f,h⟩ : Summable fun i => s.leaf i ≫ₐ p i :=
      summ.of_norm_bounded fun i => bound ..
    refine ⟨f,funext fun i => (pre (s.germ i) h).unique ?_⟩
    convert hasSum_ite_eq i (p i) using 1
    ext j
    rw [← Mor.seq_assoc]
    by_cases e : j = i
    · subst j
      simp [s.diag]
    simp [s.off (Ne.symm e),e]

end Shell

end OAI.NumberTheory.Langlands.LatticeModifications.Fid
