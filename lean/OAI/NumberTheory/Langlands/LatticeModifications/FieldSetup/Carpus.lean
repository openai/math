module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pie.Code
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Jewel
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Air

/-!
# Resolving marks by scanners on palette sockets

Lengths for an ordinary socket, varying the variant, separate by
wiggles. This gives separation
for all ordinary marks, so in a paired socket we need just the length
on its active band.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    {G : Garland a ss ι} {T : Tiara a ι} {p : Nat.Primes}

namespace Garland

def scan (G : Garland a ss ι) (p : Nat.Primes) (k : G.Socket) :
    Sampler G.marks.Atom where
  Cut := G.Cut k
  mark := G.atom k
  length w := (G.slab p k w).length

lemma Good.resolves (h : G.Good p) : Sampler.Resolves (G.scan p) where
  nonneg _ _ := (h.length_pos ..).le
  zero f e := funext fun x => h.separate (C := fun _ => ℝ) (f := f) e x

end Garland

namespace Tiara

open Marks

abbrev Finger (T : Tiara a ι) := T.Socket ⊕ a.Buckle × Bool

def scan (T : Tiara a ι) (p : Nat.Primes) : T.Finger → Sampler T.marks.Atom
  | .inl k => {
    Cut := T.base.Cut k
    mark w := embed a (T.base.atom k w)
    length w := (T.base.slab p k w).length }
  | .inr (b,l) => {
    Cut := Triptych.Ix (a.Horizon false b.1)
    mark := T.atom b l
    length j := (T.slab p b j).length }

lemma Good.resolves (h : T.Good p) : Sampler.Resolves (T.scan p) where
  nonneg := by
    rintro (k|⟨b,l⟩) w
    · exact (h.toGood.length_pos ..).le
    · exact (h.cover b).nonneg w
  zero f e := by
    have em := h.toGood.resolves.zero (fun x => f (embed a x)) (fun k => e (.inl k))
    have ordinary s k w : f (T.marks.usual s k w) = 0 :=
      congrFun em ((left a).usual s k w)
    suffices ha : ∀ b l, f (away b l) = 0 by
      funext x
      refine T.marks.casesAtom x ordinary ?_
      exact fun _ k i l => ha ⟨k,i⟩ l
    intro b l
    have eb : (∑ j, (T.slab p b j).length * f (T.atom b l j)) = 0 := e (.inr (b,l))
    rw [Finset.sum_eq_single_of_mem (.inr true) (Finset.mem_univ _)] at eb
    · exact (mul_eq_zero.mp eb).resolve_left (h.band_pos b).ne'
    · intro j _ ne
      apply mul_eq_zero.mpr
      right
      rcases j with w|(_|_)
      · exact ordinary ..
      · exact ordinary ..
      · exact (ne rfl).elim

end Tiara
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
