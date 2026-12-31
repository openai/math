module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Extract
public import OAI.NumberTheory.Langlands.Tile.Defs

/-!
# One coefficient reel

The same arithmetic geometry handles single-word and two-word reels.
A reel carries two tiles: one for a short prefix (for low columns),
one for the possibly longer prefix (for high rows with their sharp tests).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands

open NumberField

/-- The prefix of the tile uses the local reduction and lifts from it along the codec,
reduced to the given scalar ring. -/
structure Aligned
    {E : Type} [Field E] [NumberField E]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {R S : Type} [CommRing R] [CommRing S]
    (c : Codec E K) (red : 𝓞 E →+* R)
    {p : ℕ} (T : Tile R (Word K p) S) : Prop where
  top (x) : T.top (red x) = c.red p x
  sec (x) : T.sec x = red (c.τ x)

/-- Fixed data for an extraction. -/
structure Spindle where
  E : Type
  [eField : Field E]
  [eNF : NumberField E]
  K : Type
  [kField : NontriviallyNormedField K]
  [kLocal : LocalFld K]
  [kUltra : IsUltrametricDist K]
  c : Codec E K
  L : Type
  [lField : NontriviallyNormedField L]
  [lLocal : LocalFld L]
  [lUltra : IsUltrametricDist L]
  d : Codec E L
  ι : Type
  [fin : Fintype ι]
  [ne : Nonempty ι]
  /-- Passive positions on suffixes. -/
  v : Finset ι

namespace Spindle
attribute [instance] eField eNF kField kLocal kUltra lField lLocal lUltra fin ne
end Spindle

structure Reel (S : Spindle) where
  R : Type
  [ring : CommRing R]
  [finite : Finite R]
  red : 𝓞 S.E →+* R
  o : ℕ
  p : ℕ
  le : o ≤ p
  s : ℕ
  other : ℕ
  lo : Tile R (Word S.K o) (Word S.L other)
  hi : Tile R (Word S.K p) (Word S.L s)
  lo_ok : Aligned S.c red lo
  hi_ok : Aligned S.c red hi
  chain (x) : Word.reduce le (hi.top x) = lo.top x
  pass : S.ι → R
  idem : pass * pass = pass
  pass_tail (i) : hi.tail (pass i) = mask S.v i

attribute [instance] Reel.ring Reel.finite

/-- Vectors evaluated coordinatewise. -/
def applyEach (ι : Type) {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : (ι → R) →+* (ι → S) where
  toFun x := f ∘ x
  map_zero' := funext fun _ => map_zero f
  map_one' := funext fun _ => map_one f
  map_add' _ _ := funext fun _ => map_add f ..
  map_mul' _ _ := funext fun _ => map_mul f ..

@[simp] lemma applyEach_apply {ι R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x) (i) : applyEach ι f x i = f (x i) := rfl

lemma applyEach_surjective (ι : Type) {R S : Type} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (applyEach ι f) := by
  intro x
  choose y hy using fun i => hf (x i)
  exact ⟨y, funext hy⟩

namespace Reel
variable {S : Spindle} (e : Reel S)

abbrev W := S.ι → e.R
abbrev tail := Word S.L e.s
abbrev short := applyEach S.ι e.lo.top
abbrev pref := applyEach S.ι e.hi.top
abbrev passive : e.W →+ e.W := AddMonoidHom.mulLeft e.pass

lemma passive_passive (x) : e.passive (e.passive x) = e.passive x :=
  show e.pass * (e.pass * x) = e.pass * x by rw [← mul_assoc, e.idem]

lemma short_eq (x) :
    e.short x = applyEach S.ι (Word.reduce e.le).toRingHom (e.pref x) :=
  funext fun _ => (e.chain _).symm

def shortKer : AddSubgroup e.W := e.short.toAddMonoidHom.ker
def prefKer : AddSubgroup e.W := e.pref.toAddMonoidHom.ker
def reserve : AddSubgroup e.W := e.shortKer.comap e.passive
def base : AddSubgroup e.W := e.prefKer.comap e.passive
def inner : AddSubgroup e.W := e.passive.ker

lemma pref_short : e.prefKer ≤ e.shortKer := by
  intro x hx
  show e.short x = 0
  rw [short_eq, show e.pref x = 0 from hx, map_zero]

lemma base_reserve : e.base ≤ e.reserve := fun _ hx => e.pref_short hx

lemma pref_base : e.prefKer ≤ e.base := by
  intro x hx
  show e.pref (e.pass * x) = 0
  rw [map_mul, show e.pref x = 0 from hx, mul_zero]

lemma inner_base : e.inner ≤ e.base := by
  intro x hx
  show e.pref (e.passive x) = 0
  rw [show e.passive x = 0 from hx, map_zero]

lemma join_kernel : e.inner ⊔ e.prefKer = e.base := by
  refine le_antisymm (sup_le e.inner_base e.pref_base) ?_
  intro x hx
  rw [AddSubgroup.mem_sup]
  refine ⟨x - e.passive x, ?_, e.passive x, hx, sub_add_cancel ..⟩
  show e.passive (x - e.passive x) = 0
  rw [map_sub, passive_passive, sub_self]

/-- Call constraints for this reel. -/
abbrev OK {b : Board} (n k h : ℕ) (F : Calls b S.ι e.R) :=
  F.Good e.red e.lo.top e.hi.tail e.pass (S.c.base ^ e.o) (S.c.base ^ e.p) n k h S.v

end Reel

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
