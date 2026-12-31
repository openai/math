module

public import OAI.NumberTheory.Langlands.ULPlan.Map
public import OAI.NumberTheory.Langlands.Law.Pair

/-! # Lifting finite formats over ultralimit categories -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [Serre.Available.{0}] (P : ULPlan U C)

namespace ULPlan

/-- For finite sets of arrows with common source X one may replace X by a
single object admitting strict lifts of all arrows. -/
theorem common_roof_finset {X : P.cat} {α : Type*} (Y : α → P.cat) (f : ∀ a, Mor X (Y a))
    (s : Finset α) :
    ∃ (W : P.cat) (d : ∀ i, Mor (W.rep i) (X.rep i)),
      (P.map W X d).IsIso ∧
      ∀ a ∈ s, ∃ g, P.map W X d ≫ₐ f a = P.map W (Y a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X, fun _ => aid _, by simp; exact (IsoA.refl _).hom_isIso⟩
  | @insert a s _ ih =>
    obtain ⟨W,d,hd,h⟩ := ih
    obtain ⟨V,e,g,he,hg⟩ := P.roof (P.map W X d ≫ₐ f a)
    refine ⟨V, fun i => e i ≫ₐ d i, ?_⟩
    rw [P.map_seq]
    refine ⟨he.seq hd, fun b hb => ?_⟩
    rw [Mor.seq_assoc]
    rcases Finset.mem_insert.mp hb with rfl|hb'
    · exact ⟨_,hg⟩
    · obtain ⟨k,hk⟩ := h b hb'
      exact ⟨fun i => e i ≫ₐ k i, by rw [hk,P.map_seq]⟩

theorem common_roof_finite {X : P.cat} {α : Type*} [Finite α]
    (Y : α → P.cat) (f : ∀ a, Mor X (Y a)) :
    ∃ (W : P.cat) (d : ∀ i, Mor (W.rep i) (X.rep i))
      (g : ∀ a i, Mor (W.rep i) ((Y a).rep i)),
      (P.map W X d).IsIso ∧ ∀ a, P.map W X d ≫ₐ f a = P.map W (Y a) (g a) := by
  let := Fintype.ofFinite α
  obtain ⟨W,d,hd,h⟩ := P.common_roof_finset Y f Finset.univ
  choose g hg using fun a => h a (Finset.mem_univ _)
  exact ⟨W,d,g,hd,hg⟩

end ULPlan

namespace Law

/-- A strict format over an ultralimit. -/
structure Raw (α : Type) where
  src : P.cat
  tgt : P.cat
  arr : ∀ i, α → Mor (src.rep i) (tgt.rep i)

namespace Raw
variable {P} {α : Type}

@[instance_reducible] def top (R : Raw P α) : Fmt P.cat α :=
  ⟨R.src,R.tgt,fun a => P.map R.src R.tgt fun i => R.arr i a⟩

@[instance_reducible] def val (R : Raw P α) (i : I) : Fmt (C i) α :=
  ⟨_,_,R.arr i⟩

theorem exists_iso [Finite α] (p : Fmt P.cat α) :
    ∃ R : Raw P α, Nonempty (p.Iso R.top) := by
  obtain ⟨W,d,g,hd,hg⟩ := P.common_roof_finite (fun _ => p.tgt) p.arr
  let R : Raw P α := ⟨W,p.tgt,fun i a => g a i⟩
  let e : R.top.Iso p := ⟨hd.iso, .refl _, fun a => (Mor.seq_aid _).trans (hg a).symm⟩
  exact ⟨R,⟨e.symm⟩⟩

end Raw

end Law

namespace ULPlan

/-- Lifting finite parts of possibly infinite, many-source diagrams. -/
theorem family_roof {α : Type*} {β : α → Type*}
    (X : α → P.cat) (Y : ∀ a, β a → P.cat)
    (f : ∀ a b, Mor (X a) (Y a b)) (s : Finset (Σ a, β a)) :
    ∃ (W : α → P.cat) (e : ∀ a, IsoA (W a) (X a))
      (g : ∀ a b i, Mor ((W a).rep i) ((Y a b).rep i)),
      ∀ a b, (⟨a,b⟩ : Σ a, β a) ∈ s →
        (e a).hom ≫ₐ f a b = P.map (W a) (Y a b) (g a b) := by
  classical
  have one (a) :
      ∃ (W : P.cat) (e : IsoA W (X a))
        (g : ∀ b i, Mor (W.rep i) ((Y a b).rep i)),
        ∀ b, (⟨a,b⟩ : Σ a, β a) ∈ s →
          e.hom ≫ₐ f a b = P.map W (Y a b) (g b) := by
    let ι := {b : β a // (⟨a,b⟩ : Σ a, β a) ∈ s}
    have : Finite ι := Finite.of_injective
      (fun b : ι => (⟨⟨a,b.val⟩,b.property⟩ : ↥s))
      (by intro x y h; simp at h; exact Subtype.ext h)
    obtain ⟨W,d,g,hd,hg⟩ := P.common_roof_finite (fun b : ι => Y a b.val) (fun b => f a b.val)
    refine ⟨W,hd.iso,fun b => if h : (⟨a,b⟩ : Σ a, β a) ∈ s then g ⟨b,h⟩ else 0, ?_⟩
    intro b h
    simp only [dite_eq_left h]
    exact hg ⟨b,h⟩
  choose W e g h using one
  exact ⟨W,e,g,h⟩

end ULPlan
end OAI.NumberTheory.Langlands

