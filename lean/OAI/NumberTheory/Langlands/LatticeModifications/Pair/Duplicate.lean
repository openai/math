module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pairing
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ProgramBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Duplicate pairings

Exactness of programs applied to a chain witnessing an isomorphism.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac.{0}} [Abel S]
variable {R : Type*} [AddCommGroup R] [PartialOrder R]

public structure NCopy (l : Length S R) {X Y : S} (f : Mor X Y) (U : Sb X) (V : Sb Y) :
    Prop where
  pull : l.SameSb (f.pull V) U
  range : l.SameSb ⊤ (f.range ⊔ V)

lemma NCopy.length [IsOrderedAddMonoid R]
    {l : Length S R} {X Y : S} {f : Mor X Y} {U : Sb X} {V : Sb Y}
    (h : NCopy l f U V) : l U.quot = l V.quot := by
  have sb {Z : S} {A B : Sb Z} (e : l.SameSb A B) : l.sb A = l.sb B :=
    le_antisymm ((l.sb_mono le_sup_left).trans (e.le.trans (l.sb_mono inf_le_right)))
      ((l.sb_mono le_sup_right).trans (e.le.trans (l.sb_mono inf_le_left)))
  have h₁ := sb h.pull
  rw [l.sb_pull,inf_comm] at h₁
  have h₂ := sb h.range
  rw [l.sb_top] at h₂
  apply add_left_cancel (a := l.sb U)
  rw [l.sb_add_quot, ← l.ker_add_rk f, ← h₁, add_comm _ (l.sb f.ker),
    add_assoc, add_right_inj, Length.rk]
  apply add_right_cancel (b := l.sb V)
  rw [← l.modular, add_assoc, add_comm (l V.quot), l.sb_add_quot, h₂, add_comm]

variable [Tensor S] {s t : GridShape}
variable {L : Layout S s} {M : Layout S t}
variable {C D : TriCat.{0}} {E F : Ac.{0}} [Abel E] [Abel F]
variable {G : Grid s C E} {H : Grid t D F} {x : Seed L G} {y : Seed M H}
variable {σ : Scale S R}
variable {χ : C.ac → R} {ψ : D.ac → R}
variable {p : Program (L.wire L.box)} {q : Program (M.wire M.box)}
variable {P : Cert (L.wire L.box)} {Q : Cert (M.wire M.box)}

public structure Masks.Suited (x : Seed L G) (y : Seed M H)
    (P : Cert (L.wire L.box)) (Q : Cert (M.wire M.box)) {b : S} (U : Masks L M b) :
    Prop where
  left j : x.Positive (fun i => U i j)
  right i : y.Positive (fun j => U.swap j i)
  cert j : P (U L.box j)
  other i : Q (U.swap M.box i)

variable (hx : x.Good σ) (hy : y.Good σ)
variable (hp : x.Valid σ χ p P) (hq : y.Valid σ ψ q Q)

section
include hx hy hp hq

lemma double_chain [TensorExact S] {v : ℕ → S} (U : ∀ n, Masks L M (v n))
    (suited : ∀ n, (U n).Suited x y P Q)
    (d : ∀ n, Mor (v n) (v (n+1)))
    (e : ∀ i j, σ.ℓ.NExactMod
      (fun n => L.wire i ◁ₐ M.wire j ◁ₐ d n) (fun n => U n i j)) :
    σ.ℓ.NExactMod (fun n => p.wire ◁ₐ q.wire ◁ₐ d n)
      (fun n => p.after (q.second (U n L.box M.box))) := by
  refine hp.exact (fun n i => q.second (U n i M.box)) (fun n => q.wire ◁ₐ d n)
    (fun n => hx.positive_second hy hq (U n) (suited n).left
      (suited n).right (suited n).other)
    (fun n => hp.closed.second q hq.battery ((suited n).cert M.box))
    (fun i => ?_)
  have turn {Y : S} {V : ∀ n, Sb (L.wire i ⊗ₒ Y ⊗ₒ v n)} :
      σ.ℓ.NExactMod (fun n => Y ◁ₐ L.wire i ◁ₐ d n)
          (fun n => (cross _ _ _).hom.pull (V n)) ↔
        σ.ℓ.NExactMod (fun n => L.wire i ◁ₐ Y ◁ₐ d n) V :=
    hy.detector.epi_iff _ (fun _ => (cross _ _ _).hom_epic) (fun _ => rfl)
      (fun _ => cross_nat ..)
  rw [← turn]
  simp only [Program.second_cross]
  exact hq.exact _ _ (fun n => (suited n).right i) (fun n => (suited n).other i)
    (fun j => turn.mpr (e i j))

end

/-- Alternating sawtooth index; using bool makes dependent types easier. -/
private def tooth : ℕ → Bool
  | 0 => false
  | n+1 => !(tooth n)


omit [Tensor S] in
private lemma saw {X : Bool → S} (U : ∀ i, Sb (X i)) (f : ∀ i, Mor (X i) (X (!i)))
    (z : f true = 0) (l : Length S R) :
    l.NExactMod (X := X ∘ tooth) (fun n => f (tooth n)) (fun n => U (tooth n)) ↔
    NCopy l (f false) (U false) (U true) := by
  constructor
  · intro h
    refine ⟨h.zero,?_⟩
    have e : l.SameSb ((f true).pull (U false)) _ := h.succ 0
    rwa [z,Mor.zero_pull] at e
  · intro h
    refine ⟨h.pull,?_⟩
    suffices ∀ i, l.SameSb ((f (!i)).pull (U (!!i))) ((f i).range ⊔ U (!i)) from
      fun n => this (tooth n)
    rintro (_|_)
    · change l.SameSb ((f true).pull _) _
      rw [z,Mor.zero_pull]
      exact h.range
    · rw [z,Mor.range_zero,bot_sup_eq]
      exact h.pull

include hx hy hp hq

public theorem duplicate [TensorExact S] [IsOrderedAddMonoid R]
    {b b' : S} {U : Masks L M b} {U' : Masks L M b'}
    (u : U.Suited x y P Q) (u' : U'.Suited x y P Q) (f : Mor b b')
    (e : ∀ i j, NCopy σ.ℓ (L.wire i ◁ₐ M.wire j ◁ₐ f) (U i j) (U' i j)) :
    p.read q σ.ℓ (U L.box M.box) = p.read q σ.ℓ (U' L.box M.box) := by
  let v : Bool → S | false => b | true => b'
  let V : ∀ k, Masks L M (v k) | false => U | true => U'
  let d : ∀ k, Mor (v k) (v (!k)) | false => f | true => 0
  have u'' : ∀ k, (V k).Suited x y P Q
    | false => u | true => u'
  have z (X Y : S) : X ◁ₐ Y ◁ₐ d true = 0 := by
    change (tLeft X).map ((tLeft Y).map (0 : Mor b' b)) = 0
    rw [AF.map_zero,AF.map_zero]
  have t := double_chain hx hy hp hq (v := v ∘ tooth) (fun n => V (tooth n))
    (fun n => u'' (tooth n)) (fun n => d (tooth n)) (fun i j =>
      (saw (fun k => V k i j) (fun k => L.wire i ◁ₐ M.wire j ◁ₐ d k)
        (z _ _) σ.ℓ).mpr (e i j))
  exact ((saw (fun k => p.after (q.second (V k L.box M.box)))
      (fun k => p.wire ◁ₐ q.wire ◁ₐ d k) (z _ _) σ.ℓ).mp t).length

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
