module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Special
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Model
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Edge
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.SupMul.Coords.CoordEuler

/-!
# Euler normalization at the special fiber
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y : Space k} {ι : Type}

def clock : (QC.unit (Spec (P k (Option ι)))).Sec := scalar (var none)

private lemma timed : SupMul.Coords (Spec.map (back (k := k) (ι := ι))) (fun _ => clock) [()] := by
  refine ⟨by simp, ?_, ?_⟩
  · intro A u v e h
    change back ≫ u = back ≫ v at e
    refine poly_ext fun i => ?_
    cases i with
    | none => exact h () (by simp)
    | some i =>
      rw [← back_var]
      exact congrArg (fun f => f.hom (var i)) e
  · intro A y w
    let z : P k ι ⟶ A := y
    let u := poly (Option.elim · (w ()) (z.hom <| var ·))
    refine ⟨u, poly_ext ?_, fun _ _ => poly_var _ none⟩
    intro i
    change u.hom (back.hom _) = z.hom _
    rw [back_var]
    exact poly_var _ (some i)

private lemma tick :
    let z := (clock (k := k) (ι := ι)).zeros.ι
    (z ≫ Spec.map back) ≫ Spec.map face = z :=
  Space.hom_ext fun _ x => face_back (clock.mem_zeros.mp x.prop)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k] [CarrierAPI k]

private lemma norm [Good X] [Good Y] {f : X ⟶ Y} {i : Y ⟶ X} {r : ℕ}
    {t : (QC.unit X).Sec} (h : SupMul.Coords f (fun _ => t) [()])
    (e : (t.zeros.ι ≫ f) ≫ i = t.zeros.ι)
    (ci : ClosedImm i) (hy : BFlat (toPt Y) r) :
    Edge t i ∧ (eulerAt t i).eval (fundamental X) = fundamental Y := by
  let q := t.zeros.ι ≫ f
  have : IsIso q := h.tail.empty
  have e : q ≫ i = _ := e
  have cq := (ClosedImm.of_isIso q).comp ci
  rw [e] at cq
  have hz : Edge t t.zeros.ι := .intro cq rfl
  have hi : Edge t i := by
    have hz' := hz.carries.of_equiv (BEquiv.iso (inv q))
    rw [show inv q ≫ t.zeros.ι = i from
      (by rw [← e, IsIso.inv_hom_id_assoc])] at hz'
    exact hz'
  refine ⟨hi, ?_⟩
  have hk : eulerAt t t.zeros.ι = euler t := by
    apply hz.carries.post_injective
    dsimp only
    rw [eulerAt_map (Edge.rank X) t hz.carries subset_rfl, eulerOn_of t subset_rfl]
    rfl
  rw [← eulerAt_post (Edge.rank X) t hz.carries subset_rfl hi.carries subset_rfl q e, hk,
    Op.post_eval _ (BEquiv.iso q).proper hi.proper.rep, ← pull_fund h.smooth.flat hy,
    pull, ← Op.thenAs_eval _ _ rfl hz.proper.rep]
  have op : (flatOp f).thenAs (euler t) rfl = flatOp q := h.then_head
  rw [op, flatOp_iso]
  exact (BEquiv.iso q).push_op (.id_horiz _) _

lemma clock_norm [Good (Spec (P k (Option ι)))] [Good (Spec (P k ι))]
    {r : ℕ} (h : BFlat (toPt (Spec (P k ι))) r) :
    let i := Spec.map (face (k := k) (ι := ι))
    Edge clock i ∧ (eulerAt clock i).eval (fundamental _) = fundamental _ :=
  norm timed tick ((closedImm_spec _).mpr (fun x => ⟨back.hom x, by
    change (back ≫ face).hom x = x
    rw [back_face]; rfl⟩)) h

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
