module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Green
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Drop
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Exit

/-!
# Monotonicity under embedding
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}


lemma ripe_of_resp {ι : Type} [Fintype ι] {X : M.Sq ι} {p : M.Rect ι Unit}
    (hx : M.PD X) (hr : M.PD (M.resp X p)) : Ripe M (M.resp X p) := by
  refine ⟨hr, ?_⟩
  rw [M.resp_eq_sandwich, M.eye_eq, sub_sub_cancel]
  exact hx.psd.sandwich _

lemma tile_unit_eq (r : M.Sq Unit) : M.tile Unit r = r := by
  let : DecidableEq Unit := fun _ _ => Classical.propDecidable _
  refine Matrix.ext fun _ _ => ?_
  rw [ModeAlg.tile, Matrix.diagonal_apply, ite_eq_left rfl]

namespace Arc
variable (D)

/-- Embeddings among positive definite scenes never increase the
normalized rank of any structured test. Reduce to adding a single
spread pin; by positivity it can be paid at the critical rate. -/
theorem weaker (i : m.Emb n) (e : n.Emb d) (h : D.Green d) :
    D.Weaker i (i.trans e) := by
  induction e using Machine.Emb.induction with
  | iso u => exact .iso i u
  | panel => exact .pair i _ (D.green_panel _)
  | leaf n x =>
    obtain ⟨hn, s, r⟩ := (D.green_take _).mp h
    obtain ⟨z, k⟩ := D.jewel.critical hn s
      (ripe_of_resp hn.pd.cov r) (tile_unit_eq _).symm
    intro E T ht
    exact ht.weight_take_of_critical D.L i _ _ z (by rw [k]; exact D.jewel.fare _ hn)
  | transitive f g hf hg =>
    exact (hf i (D.green_hop g h)).trans (hg _ h)

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
