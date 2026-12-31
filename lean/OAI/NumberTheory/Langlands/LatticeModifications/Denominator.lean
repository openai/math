module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Lens
public import OAI.NumberTheory.Langlands.ULPlan.Sub
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Denominator lemma

An arrow in a step between rich eyes can be represented with one denominator:
a sequence of raw endomorphisms, invertible in the step.

Represent the graph as a sequence of subobjects and use column compression.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open bip

namespace Bench.Eye.Rich

variable {B : Bench} {H : Heart} {e : B.Eye H} {X Y : B.N}

/-- Compress any relation, retaining its source. -/
theorem plane (h : e.Rich) (S : Sb (bip (e.eval X) (e.eval Y))) :
    ∃ p : B.Arr X X, ∃ g : B.Arr X Y,
      (lift (e.map p) (e.map g)).range ≤ S ∧ (e.map p).range = fst.push S := by
  let d := e.eval.bipIso X Y
  let T := d.inv.push S
  let b := T.incl ≫ₐ d.hom
  have br : b.range = S := by
    rw [Mor.range_seq, Sb.range_incl]
    unfold T
    simp [← Mor.seq_push]
  obtain ⟨a, ha⟩ := h.columns T (b ≫ₐ fst)
  obtain ⟨p, hp⟩ := h.onto ((a ≫ₐ b) ≫ₐ fst)
  obtain ⟨g, hg⟩ := h.onto ((a ≫ₐ b) ≫ₐ snd)
  refine ⟨p, g, ?_, ?_⟩
  · rw [hp, hg, ← seq_lift, lift_fst_snd, Mor.seq_aid, Mor.range_seq]
    exact (b.push_le_range _).trans_eq br
  · rw [hp, Mor.seq_assoc, ha, Mor.range_seq, br]

end Bench.Eye.Rich

namespace Echo

variable {I : Type} {U : UFrame I} {B : I → Bench} {H : I → Heart}
variable {e : ∀ i, (B i).Eye (H i)}

/-- Sequence of wires admissible for the step. -/
structure Spoke (U : UFrame I) (e : ∀ i, (B i).Eye (H i)) where
  at_ : ∀ i, (B i).N
  ok : (Heart.plan U H).ok (fun i ↦ (e i).eval (at_ i))

variable [Serre.Available.{0}]

namespace Spoke

/-- Evaluation object. -/
noncomputable abbrev eval (X : Spoke U e) := (Heart.plan U H).obj _ X.ok

end Spoke

variable (X Y Z : Spoke U e)

/-- Evaluate a sequence of raw arrows. -/
noncomputable def map (f : ∀ i, (B i).Arr (X.at_ i) (Y.at_ i)) :
    Mor X.eval Y.eval :=
  (Heart.plan U H).map _ _ (fun i ↦ (e i).map (f i))

/-- Denominator lemma. -/
theorem denominator (h : ∀ i, (e i).Rich) (f : Mor X.eval Y.eval) :
    ∃ p g, (map X X p).IsIso ∧ map X X p ≫ₐ f = map X Y g := by
  let P := Heart.plan U H
  obtain ⟨S, hS⟩ := P.sub_surjective _ f.graph
  choose p g hpg hp using fun i ↦ (h i).plane (X := X.at_ i) (Y := Y.at_ i) (S i)
  refine ⟨p, g, ?_, ?_⟩
  · have he : (map X X p).Epic := by
      rw [Mor.epic_iff_range, map, ← P.sub_range, P.sub_congr _ hp,
        P.sub_push (bip X.eval Y.eval) X.eval (fun _ ↦ fst) S, hS, P.map_fst, ← range_graph,
         ← Mor.range_seq]
      simp
    exact Mor.isIso_iff.mpr ⟨(len_faithful _).monic_iff.mpr ((len_faithful _).epic_iff.mp he), he⟩
  · have hle : (lift (map X X p) (map X Y g)).range ≤ f.graph := by
      rw [map, map, ← P.map_lift, ← P.sub_range, ← hS]
      exact P.sub_mono _ hpg
    exact Mor.ext fun x ↦ by simpa [lift_apply] using hle ⟨x, rfl⟩

end Echo

namespace Lens

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {X Y : B.N} {X' Y' : ∀ i, (B' i).N}

/-- Unconstrained sails always exist for a lens into rich eyes. -/
theorem exists_sail (L : Lens e U e') (h : ∀ i, (e' i).Rich)
    (x : L.Cross X X') (y : L.Cross Y Y') (f : B.Arr X Y) :
    ∃ p g, L.Sail x y f p g :=
  let a := L.clasp x
  let b := L.clasp y
  let ⟨p, g, h₁, h₂⟩ := Echo.denominator (U := U) ⟨X', a.ok⟩ ⟨Y', b.ok⟩ h (a.lift b (e.map f))
  ⟨p, g, ⟨h₁, h₂⟩⟩

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications
