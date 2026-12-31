module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Rotor.Middle
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Land

/-! # Batched connections -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
open scoped Ac
open ActionA

namespace Rotor

open CategoryTheory.Langlands

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {y : ActionA E S} {z : (regular S).ModData y F}
  {X Y Z : TriCat.{0}} {I J : Type*}
  {u : Album F X I} {v : Album F Y J}
  {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
  {b : Budget} {price : Price Z}
  {f : AF X.ac Z.ac} {g : AF Y.ac Z.ac}
  {E' : Ac.{0}} [Abel E'] [Measured E'] {e : AF E E'}
  {m : u.SetUp z d r} {n : v.SetUp z d r}
  {t : p.Point → I} {t' : p.Point → J}
  {δ : ∀ x, IsoA (u.wire (t x)) (v.wire (t' x))}
  (ρ : Rotor m n f g e b price t t' δ)
  {y₀ : Hall S} {M : Type}
  (D : Deal m.hall y₀ M)

abbrev deal : Deal ρ.hall y₀ M where
  ker x := D.ker (t x)
  mass x := D.mass (t x)

lemma left_batch_aux (x : p.Point) :
    Connect D.batchR (ρ.deal D).batchR ρ.left (t x) x := by
  refine ⟨ρ.cuff x, fun j Ω B _ => ?_⟩
  cases j <;> exact ρ.cuff_match x _ _

variable [TensorExact S]

lemma left_batch (ex : e.Exact)
    {I : Type} [Finite I] (q : I → p.Point) :
    Connect D.batch (ρ.deal D).batch ρ.left (Batch.sum (t ∘ q)) (Batch.sum q) :=
  connect_sum _ _ _ m.shared.scale.exact (m.shared.scale.exact.seq ex) ex
    (fun _ => ρ.left_batch_aux D _)

lemma right_batch (ex : e.Exact) {D' : Deal n.hall y₀ M}
    (rule : ∀ x j Ω, D'.ker (t' x) j Ω =
      ((δ x).inv ▷ₐ y₀.wire j).pull (D.ker (t x) j Ω))
    (k : ρ.hall.batch.ix) :
    ρ.right.Holds D'.batch (ρ.deal D).batch k := by
  suffices h : ∀ x, ρ.right.Holds D' (ρ.deal D) x from
    Arch.holds_batch n.shared.scale.exact (m.shared.scale.exact.seq ex) ex (fun _ => h _)
  refine fun x => ⟨t' x, ρ.clasp x, fun j Ω B _ => ?_⟩
  erw [rule x j Ω, ← Arch.pull_amp_left]
  exact ρ.clasp_match x ex _ _

end Rotor
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
