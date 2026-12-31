module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tints
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Matched range cuts at a lens
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter
open scoped Ac

variable {B : Bench}
section

/-- The whisker of the range of a wire endomorphism at a good lamp. -/
theorem Lamp.Good.wr_range_of_end {p : Lamp B} (hp : p.Good)
    {X : B.N} (f : B.Arr X X) (E : B.N) :
    p.wr (p.eye.map f).range E = (p.eye.map (B.A.wr f E)).range := by
  have hy : ∃ g : B.Arr X X, (p.eye.map g).range = (p.eye.map f).range := ⟨_,rfl⟩
  rw [Lamp.wr, dite_eq_left hy, p.eye.map_wr, p.eye.map_wr]
  let S := (p.eye.map f).range
  obtain ⟨g,hg⟩ := hp.rich.rows S S.proj
  rw [S.ker_proj] at hg
  have both (a : B.Arr X X) (h : (p.eye.map a).range = S) :
      ExactA (p.eye.active.wr (p.eye.map a) E)
        (p.eye.active.wr (S.proj ≫ₐ g) E) := by
    have b := ExactA.iff_range.mpr (h.trans hg.symm)
    apply (len_faithful _).exact_of_rk_add
    · rw [← Active.wr_seq, b.seq_eq_zero, Active.wr_zero]
    · rw [p.eye.rk_wr, p.eye.rk_wr, ← add_mul, Length.rk_add _ b, p.eye.len_eval]
      rw [mul_assoc, ← B.rank_tensor, ← p.eye.len_eval]
  exact (both _ hy.choose_spec).range.trans (both _ rfl).range.symm
end

section

variable [Serre.Available.{0}]
variable {J : Type} (p : Lamp B) (U : UFrame J) {B' : J → Bench} (q : ∀ j, Lamp (B' j))
  (L : Lens p.eye U (fun j => (q j).eye)) {X : B.N} {X' : ∀ j, (B' j).N}

/-- Witness cuts by matching active endomorphisms. -/
def RangePair (x : L.Cross X X') (P : p.Cut X) (Q : ∀ j, (q j).Cut (X' j)) : Prop :=
  ∃ f g, L.Rel x x f g ∧ P = (p.eye.map f).range ∧
    ∀ᶠ j in U.f, Q j = ((q j).eye.map (g j)).range

namespace RangePair

variable {p U q L} (x : L.Cross X X')

theorem top : RangePair p U q L x ⊤ (fun _ => ⊤) := by
  refine ⟨_, _, L.rel_aid x, ?_, ?_⟩ <;> simp

theorem bot : RangePair p U q L x ⊥ (fun _ => ⊥) := by
  refine ⟨_, _, L.rel_zero x x, ?_, ?_⟩ <;> simp


variable {x} {P : p.Cut X} {Q : ∀ j, (q j).Cut (X' j)}

theorem tints (h : RangePair p U q L x P Q) : (L.clasp x).Tints P Q := by
  obtain ⟨f,g,r,rfl,h⟩ := h
  have ht : (L.clasp x).Tints ⊤ (fun _ => ⊤) := by
    simp [Heart.Clasp.Tints]
    exact (L.clasp x).iso.hom_epic.range
  have ht := ht.push r.clasp L.scales.exact
  simp only [Mor.push_top] at ht
  exact ht.congr (h.mono fun j e => e.symm)

theorem wr {E : B.N} {E' : ∀ j, (B' j).N} (h : RangePair p U q L x P Q)
    (hp : p.Good) (hq : ∀ᶠ j in U.f, (q j).Good) (e : L.Cross E E') :
    RangePair p U q L (L.tensor x e) (p.wr P E) (fun j => (q j).wr (Q j) (E' j)) := by
  obtain ⟨f,g,r,rfl,h⟩ := h
  refine ⟨_,_,r.wr e, hp.wr_range_of_end .., ?_⟩
  filter_upwards [hq,h] with j hg h
  rw [h, hg.wr_range_of_end]

end RangePair

/-- Row match: along with every crossed spectator. -/
structure Row (x : L.Cross X X') (P : p.Cut X) (Q : ∀ j, (q j).Cut (X' j)) : Prop where
  tints : (L.clasp x).Tints P Q
  wr {E : B.N} {E' : ∀ j, (B' j).N} (e : L.Cross E E') :
    (L.clasp (L.tensor x e)).Tints (p.wr P E) (fun j => (q j).wr (Q j) (E' j))

variable {p U q L} {x : L.Cross X X'} {P : p.Cut X} {Q : ∀ j, (q j).Cut (X' j)}

theorem RangePair.row (h : RangePair p U q L x P Q) (hp : p.Good)
    (hq : ∀ᶠ j in U.f, (q j).Good) :
    Row p U q L x P Q :=
  ⟨h.tints, fun e => (h.wr hp hq e).tints⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
