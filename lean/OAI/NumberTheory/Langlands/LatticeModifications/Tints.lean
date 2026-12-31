module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionFire
public import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Matching cuts along a lens
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter
open scoped Ac

namespace Heart.Clasp

variable [Serre.Available.{0}] {C : Ac.{0}} [Abel C]
  {I : Type} {U : UFrame I} {H : I → Heart}
variable {E : AF C (step U H).C} {X Y : C}
variable {R S : ∀ i, (H i).C} (x : Clasp E X R)

/-- Match on subobjects. -/
def Tints (s : Sb X) (t : ∀ i, Sb (R i)) : Prop :=
  x.iso.hom.push (E.sub s) = (plan U H).sub x.obj t

theorem tints_bot : x.Tints ⊥ (fun _ => ⊥) := by
  simp [Tints]

variable {x} {y : Clasp E Y S} {s s' : Sb X} {t t' : ∀ i, Sb (R i)}

theorem Tints.sup (hs : x.Tints s t) (hs' : x.Tints s' t') (he : E.Exact) :
    x.Tints (s ⊔ s') (fun i => t i ⊔ t' i) := by
  rw [Tints,he.sub_sup,Mor.push_sup,hs,hs',ULPlan.sub_sup]

theorem Tints.finSup {ι : Type*} {a : ι → Sb X} {b : ∀ i, ι → Sb (R i)}
    (h : ∀ k, x.Tints (a k) (fun i => b i k)) (he : E.Exact) (r : Finset ι) :
    x.Tints (r.sup a) (fun i => r.sup (b i)) := by
  classical
  induction r using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact x.tints_bot
  | insert k r _ ih => simp only [Finset.sup_insert]; exact (h k).sup ih he

theorem Tints.congr (hs : x.Tints s t) (h : ∀ᶠ i in U.f, t i = t' i) :
    x.Tints s t' :=
  hs.trans ((plan U H).sub_congr_ae _ h)

theorem Tints.push {f : Mor X Y} {g : ∀ i, Mor (R i) (S i)}
    (hs : x.Tints s t) (hf : x.Rel y f g) (he : E.Exact) :
    y.Tints (f.push s) (fun i => (g i).push (t i)) := by
  rw [rel_iff] at hf
  rw [Tints, he.sub_push, ← Mor.seq_push, hf, Mor.seq_push, hs]
  exact ((plan U H).sub_push x.obj y.obj g t).symm

end Heart.Clasp

namespace Lens.Grade
open PIT

variable [Serre.Available.{0}] {I J : Type} {M : Machine I} {i : I}
  {N : Machine J} {U : UFrame J}
variable {H : Heart} {H' : J → Heart} {e : (M.bench i).Eye H}
variable {e' : ∀ j, (N.bench j).Eye (H' j)}
variable {L : Lens e U e'} (C : L.Grade (M.R i) N.R)
variable (p : L.Pkt PIT.Grade)

/-- Packet subobject made of matching terms; e.g. `Plate.packet`. -/
theorem tints_clasp
    (s : ∀ k : p.idx, Sb (e.eval (M.base i (p.left.term k))))
    (t : ∀ j (k : p.idx), Sb ((e' j).eval (N.base j ((p.right j).term k))))
    (h : ∀ k, (L.clasp (C.value (p.term k))).Tints (s k) (fun j => t j k)) :
    (C.clasp p).Tints
      (Finset.univ.sup fun k => (e.eval.map (M.into i p.left k)).push (s k))
      (fun j => Finset.univ.sup fun k =>
        ((e' j).eval.map (N.into j (p.right j) k)).push (t j k)) :=
  Heart.Clasp.Tints.finSup
    (fun k => (h k).push (C.clasp_into p k) L.scales.exact) L.scales.exact _

end Lens.Grade
end OAI.NumberTheory.Langlands.LatticeModifications
