module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Rows.RowsSub
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Row mixes with tensor coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {ι : Type} [Fintype ι] {C : Ac.{0}} [Abel C] [Tensor C]
variable {D X Y Z : ι → C} {S T U : C}

/-- Coordinates as $\sum_i D_i\otimes X_i$. -/
structure Mix (D X : ι → C) (S : C) where
  rows : Rows (fun i => D i ⊗ₒ X i) S
  exact (i) : (tLeft (D i)).Exact

namespace Mix

variable (s : Mix D X S) (t : Mix D Y T) (u : Mix D Z U)

/-- Assemble component cuts. -/
def join (L : ∀ i, Sb (X i)) : Sb S :=
  s.rows.bundle fun i => (tLeft (D i)).sub (L i)

lemma mono {L M} (h : ∀ i, L i ≤ M i) : s.join L ≤ s.join M :=
  s.rows.bundle_le_bundle.mpr fun i => (tLeft (D i)).sub_mono (h i)

lemma top : s.join (fun _ => ⊤) = ⊤ := by
  simp [join, s.rows.bundle_top]

lemma bot : s.join (fun _ => ⊥) = ⊥ := by
  simp [join, s.rows.bundle_bot]

lemma sup (K L) : s.join (fun i => K i ⊔ L i) = s.join K ⊔ s.join L := by
  simp_rw [join, (s.exact _).sub_sup, s.rows.bundle_sup]

lemma inf (K L) : s.join (fun i => K i ⊓ L i) = s.join K ⊓ s.join L := by
  simp_rw [join, (s.exact _).sub_inf, s.rows.bundle_inf]

def Has (f : ∀ i, Mor (X i) (Y i)) (g : Mor S T) : Prop :=
  s.rows.Has t.rows (fun i => D i ◁ₐ f i) g

def build (f : ∀ i, Mor (X i) (Y i)) : Mor S T :=
  s.rows.build t.rows (fun i => D i ◁ₐ f i)

lemma has_build (f) : s.Has t f (s.build t f) :=
  s.rows.has_build t.rows _

namespace Has

variable {s t u} {f : ∀ i, Mor (X i) (Y i)} {g : Mor S T} (h : s.Has t f g)
include h

lemma rows : s.rows.Has t.rows (fun i => D i ◁ₐ f i) g := h

lemma push (L) : g.push (s.join L) = t.join (fun i => (f i).push (L i)) := by
  simp_rw [join, h.rows.push, (s.exact _).sub_push]
  rfl

lemma pull (L) : g.pull (t.join L) = s.join (fun i => (f i).pull (L i)) := by
  simp_rw [join, h.rows.pull, (s.exact _).sub_pull]
  rfl

lemma ker : g.ker = s.join (fun i => (f i).ker) := by
  simpa [t.bot] using h.pull (fun _ => ⊥)

lemma epic (he : ∀ i, (f i).Epic) : g.Epic :=
  h.rows.epic fun i => (s.exact i).map_epic (he i)

lemma isIso (hf : ∀ i, (f i).IsIso) : g.IsIso :=
  h.rows.isIso fun i => (tLeft (D i)).map_isIso (hf i)

lemma zero (hf : ∀ i, f i = 0) : g = 0 :=
  h.rows.zero fun i => by simp [hf]

lemma seq {f' g'} (h' : t.Has u f' g') :
    s.Has u (fun i => f i ≫ₐ f' i) (g ≫ₐ g') := by
  simp_rw [Mix.Has, wl_seq]
  exact h.rows.seq h'.rows

lemma eq {f' g'} (h' : s.Has t f' g') (hf : ∀ i, f i = f' i) : g = g' := by
  obtain rfl : f = f' := funext hf
  exact h.rows.uniq h'.rows

end Has

end Mix

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
