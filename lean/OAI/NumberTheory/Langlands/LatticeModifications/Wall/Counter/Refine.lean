module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Transplant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map

/-! # Changing model on a counter -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG Lab _root_.CategoryTheory Space Farm

variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
  {IU : Type} [Fintype IU] [DecidableEq IU] {U : Shape (.mk G IU)}
variable {σ τ : Type} {P : Counter S σ} {Q : Counter T τ}

lemma Map.good_transplant [Finite σ] {g : Map P Q} (n : Q.M.Sees)
    (nonneg : ∀ ⦃w⦄, 0 ≤ w → 0 ≤ g.wd w)
    {f : P.M.Transplant Q.M} (h : f.OK) (e : g.fee = f.fee)
    (m : ∀ w, Q.L (g.wd w) = EPicR.pull f.map (P.L w)) :
    g.Good where
  nonneg r := nonneg r
  rational r := e ▸ h.rational r
  eff r := e ▸ h.eff r
  scalar := e ▸ h.scalar
  apart {d _} a b dis := by
    rw [e]
    apply Set.disjoint_left.mpr
    rintro p r s
    obtain ⟨p,rfl⟩ := n (h.eff a) r
    have r : p ∈ Q.M.supp (f.fee d) := r
    change p ∈ Q.M.supp _ at s
    rw [h.supp a] at r
    rw [h.supp b] at s
    exact Set.disjoint_left.mp dis r s
  triv {z _ _} d t := by
    rw [m,e,h.cl,← map_sub]
    intro Z I i a r k
    rw [← EPicR.pull_comp]
    apply t _ r
    intro p
    have k : ptMap i p ∈ Q.M.supp (f.fee z) := by
      simpa [supp,ptMap_comp] using k p
    rw [h.supp d] at k
    rw [ptMap_comp,ptMap_comp]
    exact k
  weak w := by
    rw [m,e,h.cl,← map_sub]
    exact GD.weak_pull f.map w

/-- Refinement: transplant with same horizontal widths -/
abbrev Refine (P : Counter S σ) (Q : Counter T σ) := P.M.Transplant Q.M

namespace Refine

variable {Q : Counter T σ} {W : Counter U σ}

abbrev id (P : Counter S σ) : Refine P P := Transplant.id _
abbrev comp (g : Refine Q W) (f : Refine P Q) : Refine P W := Transplant.comp g f

def toMap (f : Refine P Q) : Map P Q := ⟨.id,f.fee⟩

structure Nice (f : Refine P Q) : Prop extends f.OK where
  hor (w) : Q.L w = EPicR.pull f.map (P.L w)

lemma nice_id : Nice (id P) :=
  ⟨Transplant.ok_id,fun _ => (EPicR.pull_id _).symm⟩

lemma Nice.comp {g : Refine Q W} {f : Refine P Q} (b : Nice g) (a : Nice f) :
    Nice (P:=P) (Q:=W) (g.comp f) where
  toOK := b.toOK.comp a.toOK
  hor _ := by rw [b.hor,a.hor,← EPicR.pull_comp]; rfl

variable [Finite σ]

@[simp] lemma wd (f : Refine P Q) (w) : f.toMap.wd w = w := Map.wd_id (P:=P) _

lemma lit (f : Refine P Q) : f.toMap.Lit := fun _ _ i => by rwa [wd]

lemma Nice.good {f : Refine P Q} (h : Nice f) (n : Q.M.Sees) : f.toMap.Good :=
  Map.good_transplant n (fun _ i => by rwa [wd]) h.toOK rfl
    (fun _ => by rw [wd,h.hor])

end Refine

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
