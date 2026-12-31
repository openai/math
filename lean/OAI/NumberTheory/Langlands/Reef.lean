module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Salt
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Wind
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Removing lens denominators at a bank

Horizontal slot crossings. In regular target years, use a generalized
inverse of the raw denominator. After step it is an actual inverse.
To keep supports, move into the bank fixing the denominator.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac

namespace LatticeModifications.Lens

def Split (B : Bench) : Prop :=
  ∀ (X Y : B.N) (f : B.Arr X Y), f.Regular

theorem Split.supported {B : Bench} (h : Split B)
    {X Y : B.N} {f : B.Arr X Y} {r : B.S.Region} (hr : B.S.Bank r)
    (hf : B.s.Supports r f) :
    ∃ g, f ≫ₐ g ≫ₐ f = f ∧ B.s.Supports r g := by
  obtain ⟨t, ht, e, htf⟩ := hf.shrink
  obtain ⟨m, hm, b, _⟩ := hr.fresh ht
  obtain ⟨g, hg⟩ := h X Y f
  refine ⟨B.s.move m g, ?_, (B.s.supports_move m g).mono ?_⟩
  · rw [← htf.fix hm, ← Stored.move_seq, ← Stored.move_seq, hg]
  · exact b.trans (sup_le e le_rfl)

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
    {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)} (L : Lens e U e')
    {X Y : B.N} {X' Y' : ∀ i, (B' i).N}

/-- Lens issuance without denominators. -/
def Clears (r : B.S.Region) (d : ∀ i, (B' i).S.Region) : Prop :=
  ∀ {X Y X' Y'} (x : L.Cross X X') (y : L.Cross Y Y')
    (f : B.Arr X Y), B.s.Supports r f →
      ∃ f', L.Rel x y f f' ∧ ∀ i, (B' i).s.Supports (d i) (f' i)

variable {L}

open Heart Heart.Clasp

private theorem undivide
    {x : L.Cross X X'} {y : L.Cross Y Y'} {f p g}
    (hf : L.Sail x y f p g)
    (q : ∀ i, (B' i).Arr (X' i) (X' i))
    (hq : ∀ᶠ i in U.f, p i ≫ₐ q i ≫ₐ p i = p i) :
    L.Rel x y f (fun i => q i ≫ₐ g i) := by
  let a := L.clasp x
  let p' := fun i => (e' i).map (p i)
  let q' := fun i => (e' i).map (q i)
  have ep : a.map a q' ≫ₐ a.map a p' = aid _ := by
    apply hf.clasp.isIso.cancel_left.mp
    rw [Mor.seq_aid, ← map_seq, ← map_seq]
    apply ULPlan.map_congr_ae
    filter_upwards [hq] with i hi
    dsimp [p', q']
    rw [← Bench.Eye.map_seq, ← Bench.Eye.map_seq, hi]
  simp only [Lens.rel_iff, Bench.Eye.map_seq, Clasp.Rel]
  rw [map_seq _ a, ← hf.clasp.eq, ← Mor.seq_assoc, ep, Mor.aid_seq]

theorem Issues₂.clears {r d} (h : L.Issues₂ r d)
    (hs : ∀ᶠ i in U.f, Split (B' i))
    (hb : ∀ᶠ i in U.f, (B' i).S.Bank (d i)) :
    L.Clears r d := by
  intro X Y X' Y' x y f hf
  obtain ⟨p, g, _, v, _, s⟩ := h x y f _ hf (B.s.supports_aid r X)
  have one (i) : ∃ q, (Split (B' i) → (B' i).S.Bank (d i) → p i ≫ₐ q ≫ₐ p i = p i) ∧
      (B' i).s.Supports (d i) q := by
    by_cases ok : Split (B' i) ∧ (B' i).S.Bank (d i)
    · obtain ⟨q, e, w⟩ := ok.1.supported ok.2 (s i).1
      exact ⟨q, fun _ _ => e, w⟩
    · exact ⟨0, fun a b => (ok ⟨a, b⟩).elim, (B' i).s.supports_zero ..⟩
  choose q eq sq using one
  exact ⟨_, undivide v q ((hs.and hb).mono fun i a => eq i a.1 a.2),
    fun i => (sq i).seq (s i).2.1⟩

end LatticeModifications.Lens

namespace ArithmeticShtukas.Galley

open LatticeModifications

variable {K : Ac} [Tensor K] {S : Store}

theorem Salt.split (x : Salt K S) : Lens.Split x.B := by
  intro X Y f
  let g : Mor (x.Ws.F X) (x.Ws.F Y) := f
  change g.Regular
  obtain ⟨a, ha⟩ := Stock.Sound.split g.factor g.factor_epic
  obtain ⟨s, hs⟩ := Stock.Sound.split _ g.range.proj_epic
  obtain ⟨b, hb, _⟩ := g.range.short.left_of_right_split s hs
  refine ⟨b ≫ₐ a, ?_⟩
  conv_lhs => lhs; rw [← g.factor_incl]
  have j : a ≫ₐ g = g.range.incl := by
    calc
      _ = a ≫ₐ g.factor ≫ₐ g.range.incl := by rw [g.factor_incl]
      _ = _ := by rw [raₐ% ha]
  rw [Mor.seq_assoc, Mor.seq_assoc, j, raₐ% hb, g.factor_incl]

end ArithmeticShtukas.Galley
end OAI.NumberTheory.Langlands
