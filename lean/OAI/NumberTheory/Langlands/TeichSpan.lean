module

public import OAI.NumberTheory.Langlands.LatticeModifications.TeichOrientation
public import OAI.NumberTheory.Langlands.AG.ChowLocalization
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen

/-! # The Chow group of a digit chart -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.teich
open AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [ChowModelAPI k] [FlatBasic k] [TotalChowAPI k]

omit [ChowModelAPI k] in
public lemma _root_.OAI.NumberTheory.Langlands.AG.AffSpace.homotopy (X : Space k) (ι : Type) [Finite ι] :
    (flatOp (AffSpace.π X ι)).Homotopy (-Nat.card ι : ℤ) := by
  let h := QC.free_hasRank X ι
  have e : inv (AffSpace.fromTotal X ι) ≫ (QC.free X ι).totalProj = AffSpace.π .. := by
    rw [← AffSpace.fromTotal_π, IsIso.inv_hom_id_assoc]
  rw [← flatOp_thenAs h.bsmooth.flat (BSmooth.iso _).flat e, flatOp_iso (inv _)]
  simpa using (total_homotopy h).thenAs (BEquiv.homotopy_iso _) e


variable [FlatCyclesAPI k] [Good (pt k)] [ChowPointAPI k]
  {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {l : ℕ}

omit [FlatBasic k] in
public lemma span (β : Op (toPt (teich p k n E l))) :
    ∃ q : ℚ, β = q • orient .. := by
  let hb := (AffSpace.bsmooth (pt k) (Teich.Index n E l)).flat
  let hc := (Teich.openImm k n E l).bsmooth.flat
  let hd := (PerfectEquiv.proj p (Teich.basic k n E l)).homotopy
  have := hb.rep.source
  have := hc.rep.source
  have := hd.rep.source
  obtain ⟨x,hx⟩ := hd.bijective.eval.2 (β.eval (ptClass k))
  obtain ⟨y,rfl⟩ := flat_surjective hc x
  obtain ⟨z,rfl⟩ := (AffSpace.homotopy ..).bijective.eval.2 y
  refine ⟨ptDeg k z, ?_⟩
  rw [← ofCH_eval_pt β, ← ofCH_eval_pt (orient ..), ← map_smul, ← map_smul,
    ptDeg_spec, ← hx, orient_eq p k n E l (PerfectEquiv.proj p (Teich.basic k n E l)).bequiv]
  erw [
    Op.thenAs_eval _ _ _ hd.rep,
    ← flatOp_thenAs hb hc (h := toPt _) rfl, Op.thenAs_eval _ _ _ hc.rep]

omit [FlatCyclesAPI k] [Good (pt k)] [ChowPointAPI k]
  [AffineHomotopyAPI k] [TotalChowAPI k] [Finite E] in
public lemma zero (h : BEquiv (toPt (teich p k n E 0))) :
    orient p k n E 0 = h.op := by
  have : IsIso (toPt (Teich.basic k n E 0)) :=
    ⟨Teich.origin .., hom_ext fun _ _ => Subtype.ext (Prod.ext rfl (funext fun m =>
      Fin.elim0 m.2.2.2)), rfl⟩
  let hb := (PerfectEquiv.proj p (Teich.basic k n E 0)).bequiv
  rw [orient_eq _ _ _ _ _ hb, flatOp_iso]
  exact BEquiv.then_equiv _ _ h rfl

end OAI.NumberTheory.Langlands.LatticeModifications.teich
