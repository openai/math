module

public import OAI.NumberTheory.Langlands.GradeAccess
public import OAI.Combinatorics.Langlands.GradeLimit.GradeSpot
public import OAI.NumberTheory.Langlands.RankSpanUnit
import OAI.Combinatorics.Langlands.GradeLimit.GradeSpotLocal

/-!
# Localized access, via physical slot reads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeAccess

open Combinatorics.Langlands

open Filter

variable {I : Type*} {L S : I → Type*} {M : Type*}

/-- A localized access, for reading physical slot lattices `S` into normalized
slots under `x` (in raw units), respectively `y` (final). -/
@[instance_reducible]
def slot [CompleteLattice M] (g : GradeAccess L M) (x : g.Raw) (y : M)
    (r : ∀ i, S i → L i) : GradeAccess S (RankUnit y) where
  Raw := RankUnit x
  gut u := RankUnit.cut x (g.gut fun i => r i (u i))
  write a b := g.write a.val b.val

variable [CompleteLattice M] [Ranked M] [CutOK M] {g : GradeAccess L M}
  {x : g.Raw} {y : M}

theorem Sound.slot (h : g.Sound) (hxy : g.write x y)
    (r : ∀ i, S i → L i) :
    (g.slot x y r).Sound := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨hx, hy⟩ := (hs ..).mp hxy
  refine ⟨s.onUnit hx hy, ?_⟩
  intro a b
  change g.write a.val b.val ↔ _
  rw [hs, RankSpan.onUnit_visible]
  exact and_congr_right fun ha => by
    rw [← s.onUnit_send hx hy ha]
    exact RankUnit.val_injective.eq_iff

variable [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
  {U : UFrame I} {n : I → ℕ} {f : ∀ i, RankStair (n i) (L i)}
  {a : ∀ i, RankStair (n i) (S i)} {c : I → ℝ}

/-- The slot access presents genuine graded ranks, without losing raw grades
by intersection with the raw slot boundary. -/
structure SlotOK (g : GradeAccess L M) (U : UFrame I) {n : I → ℕ}
    (a : ∀ i, RankStair (n i) (S i)) (x : g.Raw) (y : M)
    (r : ∀ i, S i → L i) : Prop
    extends (g.slot x y r).Valid U a (fun _ => 1) where
  slot_val (u) : ((g.slot x y r).gut u).val = g.gut fun i => r i (u i)

/-- Spot criterion. -/
theorem Valid.slot (h : g.Valid U f c)
    {r : ∀ i, S i → L i}
    (hxy : g.write x y)
    (hn : rk x ≠ 0)
    (ht : g.gut (fun i => r i ⊤) = x)
    (hs : ∀ᶠ i in U.f, GradeLimit.Spot (c i) (rk x) (f i) (a i) (r i))
    (he : Tendsto (fun i => c i * GradeLimit.excess (f i) (a i) (r i)) U.f (nhds 0)) :
    g.SlotOK U a x y r := by
  obtain ⟨G, rfl, hG⟩ := h.grader
  have hloc : G.Local x a r := ⟨by rw [hG, ht], hn, hs, he⟩
  refine ⟨⟨h.toSound.slot hxy _, hloc.localGrade, rfl, ?_⟩, ?_⟩
  · rw [hloc.localGrade_cut]
    funext u
    rw [GradeLimit.slot, hG]
    rfl
  · intro u
    change (RankUnit.cut x (g.gut _)).val = _
    rw [← hG]
    exact hloc.slot_val u

variable {r : ∀ i, S i → L i}

omit [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)] in
theorem SlotOK.read_iff (h : g.SlotOK U a x y r)
    (u) (z : RankUnit y) :
    (g.slot x y r).Read u z ↔ g.Read (fun i => r i (u i)) z.val := by
  change g.write ((g.slot x y r).gut u).val z.val ↔ _
  rw [h.slot_val]
  rfl

end OAI.NumberTheory.Langlands.GradeAccess
