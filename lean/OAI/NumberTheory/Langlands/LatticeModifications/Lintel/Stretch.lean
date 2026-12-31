module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Nozzle
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame

/-!
# Horizontal classes vanish in stretches
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel

open AG Space _root_.CategoryTheory Wall

section
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

lemma fee_pt (x : Fee (pt k)) : x = 0 := by
  induction x using fee_induction with
  | line L =>
    have h : L.cls = 0 := by
      have : IsLocalRing (baseAlg k) := inferInstanceAs (IsLocalRing k)
      obtain ⟨e⟩ := QC.Line.Frame.nonempty L (A := baseAlg k) ()
      let d {A} (y : pt k A) : L.Frame y := e.map (fromBase A) rfl
      refine L.cls_eq_zero_iff.mpr ⟨QC.isoOfEquiv (fun y => (d y).coeffL) ?_⟩
      intro A B y z f h m
      have t : (d y).map f h = d z := by
        simpa [d] using (QC.Line.Frame.map_map e (fromBase _) f (y := y) rfl h)
      rw [← t]
      exact (d y).coeff_map ..
    rw [issue,h,map_zero]
  | add _ _ a b => rw [a,b,add_zero]
  | smul _ _ a => rw [a,smul_zero]

lemma send_const (f : X ⟶ Y) (y : pt k ⟶ Y) (h : f = toPt _ ≫ y)
    (x : Fee Y) : send f x = 0 := by rw [h,send_comp,fee_pt (send y x),map_zero]

def strip (G : GD X) : G.lineR →ₗ[ℝ] Fee X :=
  RealCoeff.map (EPic.forget _)


lemma strip_cls (L : ELine G) : strip _ (RealCoeff.of L.cls) = issue L.val :=
  RealCoeff.map_of _ _

lemma strip_pull {f : X ⟶ Y} (F : GD.Map G H f) (x : H.lineR) :
    strip _ (GD.linePull F x) = send f (strip _ x) := by
  induction x using RealCoeff.inductionOn with
  | of' x =>
    have h : GD.linePull F (RealCoeff.of x) = RealCoeff.of (EPic.pull F x) :=
      GD.linePull_tmul ..
    rw [h,strip,strip,send,RealCoeff.map_of,RealCoeff.map_of,
      RealCoeff.map_of, EPic.forget_pull]
  | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
  | smul _ _ a => rw [map_smul,map_smul,map_smul,map_smul,a]

end
namespace Stretch

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
  {f : M.space ⟶ O.space} {s : Cup.Stroke M.gd} {y} {x} {r : ℝ}

lemma horizontal {m} (hf : LiesOver M f m) (L)
    (h : x + r • GD.linePull M.gdSp s.cl =
      GD.linePull M.special.baseMap L) :
    Stretch M f s y x r := by
  intro V v _ e
  rw [h,← strip,strip_pull,← send_comp]
  apply send_const _ (here y ≫ O.base)
  simp only [Special.base, Layer.spBase, ← Category.assoc]
  rw [← Category.assoc] at e
  rw [← e, Category.assoc v, ← hf.special.w]
  rfl


lemma add {z} {t : ℝ}
    (hx : Stretch M f s y x r) (hz : Stretch M f s y z t) :
    Stretch M f s y (x + z) (r + t) := by
  intro V v hv e
  rw [add_smul,add_add_add_comm,map_add,map_add,hx _ hv e,hz _ hv e,add_zero]

lemma smul (hx : Stretch M f s y x r) (t : ℝ) :
    Stretch M f s y (t • x) (t*r) := by
  intro V v hv e
  rw [mul_smul, ← smul_add,map_smul,map_smul,hx _ hv e,smul_zero]

end Stretch

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
