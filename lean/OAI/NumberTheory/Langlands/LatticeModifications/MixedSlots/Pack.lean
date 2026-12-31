module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Audition.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Rectangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.PoseMerge

/-!
# Cartesian product of capsules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

variable {a : Trial w}

namespace Trial

abbrev Lists (a : Trial w) := ∀ b, Set (Σ i, a.Part b i)

def lists (L : a.Lists) (s : Finset w.B) : Set (Σ i, a.Pose i) :=
  {x | ∀ b ∈ s, ⟨x.1, x.2 b⟩ ∈ L b}

def update (a : Trial w) (b i) (y : a.Part b i) (z : a.Pose i) : a.Pose i :=
  Function.update z b y

end Trial

namespace Audition

open CategoryTheory.Langlands

open scoped Ac
open Trial Lab Capsule

variable {K : LabelKit} {R : RateAtlas K} {s : Finset w.B} {b : w.B}

private lemma gate (hb : b ∉ s) (L : w.B → Lab K) {V : Lab K → Type} (G : Weaver V) :
    ∃ g : Gate ((L b).prod (stack L s)) (stack L (insert b s)), ∀ y : ∀ b, V (L b),
      G.act g (G.mul (y b) (G.tuck y s)) = G.tuck y (insert b s) := by
  have cat : CatWords {b} s (insert b s) :=
    { eq := Finset.singleton_union .., disj := Finset.disjoint_singleton_left.mpr hb }
  refine ⟨((stack.single L b).symm.prod (.refl _)).trans (stack.merge L cat), fun y => ?_⟩
  rw [G.act_trans, G.act_prod, G.act_refl, ← G.tuck_single, G.tuck_merge]

variable [GenericKit.{0}] [VelocityKit.{0}] {f : Fleet R p}

private lemma iso {C : Ac.{0}}
    [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C}
    (hf : f.Rigorous) (h : f.has D) (hb : b ∉ s) (L : w.B → Lab K) :
    ∃ φ : IsoA (D.wire (L b) ⊗ₒ D.wire (stack L s)) (D.wire (stack L (insert b s))),
      ∀ y : ∀ b, D.cuts (L b),
        ((gen C).iso φ).sub ((y b).tensor (D.weave.tuck y s))
          = D.weave.tuck y (insert b s) := by
  obtain ⟨q, _, rfl⟩ := hf.member h
  obtain ⟨g, hg⟩ := gate hb L q.vox.weave
  exact ⟨_, fun y => (q.rep.genericPair g _ _).trans (hg y)⟩

lemma rectangle (x : Audition a f) (hf : f.Rigorous) (L : a.Lists) (hb : b ∉ s) :
    ∃ e, Rectangle (x.block b) (x.band s) (x.band (insert b s)) a.U e
        (L b) (lists L s) (lists L (insert b s)) ∧
      ∀ i y z, ⟨i, y⟩ ∈ L b → ⟨i, z⟩ ∈ lists L s →
        ⟨i, a.update b i y z⟩ ∈ lists L (insert b s) ∧
        PairCut (x := x.block b) (y := x.band s) (z := x.band (insert b s))
          e i y z (a.update b i y z) := by
  choose φ hφ using fun i => iso hf (x.has i) hb (a.partLab R i)
  let e : Aerial.Pairing (x.block b).aerial (x.band s).aerial (x.band (insert b s)).aerial :=
    { iso := φ
      unit := fun i => by
        change (x.band _).unit _ = _ * (x.band s).unit _
        rw [band_unit, band_unit, Finset.prod_insert hb]
        rfl }
  refine ⟨e, ?_⟩
  let cut := PairCut (x := x.block b) (y := x.band s) (z := x.band (insert b s)) e
  have ok (i) (t : a.Pose i) : cut i (t b) t t :=
    hφ i (a.partCut _ i t)
  have pair i y z (hy : ⟨i, y⟩ ∈ L b) (hz : ⟨i, z⟩ ∈ lists L s) :
      ⟨i, a.update b i y z⟩ ∈ lists L (insert b s) ∧ cut i y z (a.update b i y z) := by
    let t := a.update b i y z
    have ey : t b = y := Function.update_self ..
    have ez b' (h : b' ∈ s) : t b' = z b' :=
      Function.update_of_ne (ne_of_mem_of_not_mem h hb) ..
    constructor
    · intro b' h
      change ⟨i, t b'⟩ ∈ L b'
      rcases Finset.mem_insert.mp h with rfl | hs
      · rw [ey]; exact hy
      · rw [ez b' hs]; exact hz b' hs
    · change cut i y z t
      have he : (x.band s).cut i t = (x.band s).cut i z :=
        (x.vox i).weave.tuck_congr _ _ _ fun b' h =>
          congrArg ((x.block b').cut i) (ez b' h)
      unfold cut PairCut
      rw [← ey, ← he]
      exact ok i t
  refine ⟨⟨Eventually.of_forall fun i => ?_, Eventually.of_forall fun i t ht => ?_,
    Eventually.of_forall fun i y z hy hz => ⟨_, pair i y z hy hz⟩⟩, pair⟩
  · rw [band_mass, band_mass, Finset.prod_insert hb]
  · exact ⟨_, _, ht _ (Finset.mem_insert_self ..),
      fun _ h => ht _ (Finset.mem_insert_of_mem h), ok i t⟩

end Audition
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
