module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bracket
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Latch
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Bracket with asynchronous viewer changes transported by swivel

We work with two archives (old X and new X′) for one axis, and likewise
Y,Y′. The transition data is needed for selected incidences i→i′ (for
every new observation i′) and j′→j (for every old observation j).
On every selected pair suppose:

* viewers change by naked maps (clean and glowing);
* simultaneous transport of the passive kernels holds on disjoint rotations;
* masses agree.

Then we produce a middle ledger and couplings, including rectangular credit.
Combine with `Deal.bracket`.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E]
  {F : AF S E} {A : Active F} {T : Store} {d : Stored T A}

private lemma pivot (desc : Latch d) {bank : Bank S} (duel : Duel bank A)
    (ex : F.Exact)
    {X X' Y Y' : S} {α : IsoA (F X) (F X')} {β : IsoA (F Y') (F Y)}
    {U : Sb (X ⊗ₒ Y)} {V : Sb (X' ⊗ₒ Y')} (hu : bank U 0)
    (h : Swivel d α β.symm (F.sub U) (F.sub V)) :
    ∃ W : Sb (X' ⊗ₒ Y),
      bank W 0 ∧
      F.sub U = (A.wr α.hom Y).pull (F.sub W) ∧
      F.sub ((tBraid Y' X').hom.pull V) =
        (A.wr β.hom X').pull (F.sub ((tBraid Y X').hom.pull W)) := by
  obtain ⟨W, he⟩ := h.middle_passive desc
  refine ⟨W, duel.left α.hom he.symm hu, ?_, ?_⟩
  · rw [he]
    exact ((A.wrIso α Y).hom_monic.pull_push _).symm
  · rw [ex.sub_pull, ex.sub_pull, ← Mor.seq_pull, A.wr_braid, Mor.seq_pull, he, h.middle]
    congr 1
    exact ((A.wlIso X' β).hom_monic.pull_push _).symm

universe u

variable [Measured S] [Measured E]
  {C C' D D' : TriCat.{0}}
  {I I' J J' : Type u}
  {x : Album F C I} {x' : Album F C' I'}
  {y : Album F D J} {y' : Album F D' J'}
  {act act₂ : ActionA E S} {z : (regular S).ModData act F}
  {z₂ : (regular S).ModData act₂ F} {r r₂ : T.Region}

/-- Couplings and middle credit for a swivel-compatible change. -/
theorem swing {bank : Bank S}
    {lhs : x.SetUp z d r} {lhs' : x'.SetUp z d r}
    {rhs : y.SetUp z₂ d r₂} {rhs' : y'.SetUp z₂ d r₂}
    {M : Type} (old : Deal lhs.hall rhs.hall M) (newer : Deal lhs'.hall rhs'.hall M)
    (desc : Latch d) (duel : Duel bank A)
    (paid : ∀ i j ω, bank (old.ker i j ω) 0)
    {f : Matinee x.seed x'.seed} {g : Matinee y'.seed y.seed}
    (fs : Shifter f.play) (gs : Shifter g.play)
    (s : I' → I) (t : J → J')
    (α : ∀ i, IsoA (F (x.wire (s i))) (F (x'.wire i)))
    (β : ∀ j, IsoA (F (y'.wire (t j))) (F (y.wire j)))
    (hf : ∀ i, x.Glows x' f (s i) i (α i) ∧ GlowClean d r (α i).hom)
    (hg : ∀ j, y'.Glows y g (t j) j (β j) ∧ GlowClean d r₂ (β j).hom)
    (mass : ∀ i j, old.mass (s i) j = newer.mass i (t j))
    (swivel : ∀ i j ω, Swivel d (α i) (β j).symm
      (F.sub (old.ker (s i) j ω)) (F.sub (newer.ker i (t j) ω))) :
    ∃ bridge : Deal lhs'.hall rhs.hall M,
      (∀ i j ω, bank (bridge.ker i j ω) 0) ∧
      (∃ a : Arch lhs.hall.toHouse lhs'.hall.toHouse,
        a.send = f.play ∧ Deal.Coupling old bridge a) ∧
      (∃ b : Arch rhs'.hall.toHouse rhs.hall.toHouse,
        b.send = g.play ∧ Deal.Coupling newer.swap bridge.swap b) := by
  choose k kp kl kr using fun i j ω =>
    pivot desc duel lhs.shared.scale.exact (paid (s i) j ω) (swivel i j ω)
  let bridge : Deal lhs'.hall rhs.hall M := ⟨k, fun i j => old.mass (s i) j⟩
  refine ⟨bridge, kp, ?_, ?_⟩
  · apply lhs.diffuse lhs' fs
    exact fun i => ⟨s i, α i, (hf i).1, (hf i).2, fun _ => rfl, kl i⟩
  · apply rhs'.diffuse rhs gs
    exact fun j => ⟨t j, β j, (hg j).1, (hg j).2, fun i => (mass i j).symm,
      fun i => kr i j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
