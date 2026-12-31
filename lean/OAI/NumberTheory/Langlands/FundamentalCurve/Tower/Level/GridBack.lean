module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ribbon
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.End

/-!
# Ribbon spool background
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open HeckeLFunctions Align ArithmeticIntersections Wires.Denoms
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]
variable {L : T.Level} [L.CoreScores] [L.Running]
variable {ι : Type} {c : Context L.ground.Z} {X : L.Spool}
variable (D : L.wires.Denoms) (r : RayGrid L.ground c ι)
variable [L.ground.LambdaRules] [L.arena.Top] [D.Laws]

def gridBack : Back L ι where
  alg X := {
    carrier := {f | D.Ribbon r (fun i => KEnd.hom (X.sendEnd (f i)))}
    add_mem' := by
      intro f g hf hg
      apply (Ribbon.add hf hg).congr
      intro i
      rw [Pi.add_apply,Pi.add_apply,map_add,map_add]
    mul_mem' := by
      intro f g hf hg
      apply (Ribbon.seq hg hf).congr
      intro i
      rw [Pi.mul_apply,map_mul,KEnd.hom_mul]
    algebraMap_mem' := by
      intro a
      change D.Ribbon r (fun _ => KEnd.hom (X.sendEnd (algebraMap B.k _ a)))
      rw [X.sendEnd.commutes]
      exact Ribbon.const (L.wires.clear_scalar _ _).strict }


lemma mem_gridBack {f} :
    f ∈ (gridBack D r).alg X ↔ D.Ribbon r (fun i => X.send X (KEnd.hom (f i))) := by
  change (D.Ribbon r (fun i => KEnd.hom (X.sendEnd (f i)))) ↔ _
  simp only [Spool.hom_sendEnd]

variable {D r}

lemma valid_gridBack : (gridBack D r).Valid where
  strict {X} _ h i := (X.strict_send X _).mp (((mem_gridBack D r).mp h).strict i)
  const {X} _ h := (mem_gridBack D r).mpr (Ribbon.const ((X.strict_send X _).mpr h))
  wr {X f} h Y := (mem_gridBack D r).mpr
    ((((mem_gridBack D r).mp h).wr _).congr (fun i => (X.send_wr X Y _).symm))
  wl {X f} h Y := (mem_gridBack D r).mpr
    ((((mem_gridBack D r).mp h).wl _).congr (fun i => (X.send_wl X Y _).symm))
  conj {X f} h Y e he := by
    rw [mem_gridBack]
    apply (Ribbon.seq (Ribbon.const ((Y.strict_send X _).mpr he.inv))
      (((mem_gridBack D r).mp h).seq (Ribbon.const ((X.strict_send Y _).mpr he.hom)))).congr
    intro i
    rw [← Spool.send_seq,← Spool.send_seq]; rfl
  unit {X} f h := by
    choose e he ee using h
    let g : ι → X.End := fun i => (e i).inv
    have hg : g ∈ (gridBack D r).alg X := by
      rw [mem_gridBack]
      apply (((mem_gridBack D r).mp f.property)).inverse
      · intro i
        rw [← Spool.send_seq, ← ee]
        change X.send X ((e i).hom ≫ₐ (e i).inv) = _
        rw [(e i).hom_inv, Spool.send_aid]
      · intro i
        rw [← Spool.send_seq, ← ee]
        change X.send X ((e i).inv ≫ₐ (e i).hom) = _
        rw [(e i).inv_hom, Spool.send_aid]
      · exact fun i => (X.strict_send X _).mpr (he i).inv

    refine ⟨⟨f,⟨g,hg⟩,Subtype.ext (funext fun i => ?_),Subtype.ext (funext fun i => ?_)⟩, rfl⟩
    · change (e i).inv ≫ₐ KEnd.hom (f.val i) = aid _
      rw [← ee,(e i).inv_hom]
    · change KEnd.hom (f.val i) ≫ₐ (e i).inv = aid _
      rw [← ee,(e i).hom_inv]

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
