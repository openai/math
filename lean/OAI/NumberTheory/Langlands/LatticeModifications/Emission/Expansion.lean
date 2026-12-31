module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery

/-!
# Expanding the pose
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}

variable {i : S.Pad U} {j : T.Pad V} {a : ℝ}

namespace Years

structure Stretch (x : Years K S) (β : TempoBand U) (p : x.Buttons) (s : ℕ → ℕ)
    (A A' : S.Patch) (g F F' : Face) : Prop where
  left : x.Ground β p s A g F
  right : x.Ground β p s A' g F'
  le : F ⊆ F'
  opens : A.Opens A' β F

namespace Stretch

variable {A' : S.Patch} {F' : Face} (h : x.Stretch β p s A A' g F F')
include h

omit [Serre.Available] in
lemma sub : ((A.sector U g F).zone β).Sub ((A'.sector U g F').zone β) where
  station z := by
    refine ⟨⟨⟨z.pal.1,z.pal.2.trans h.le⟩, z.valid,z.time,?_,z.top⟩,
      h.opens ((h.left.era.under z.toLayout).mono z.pal.2) z.works⟩
    intro c m
    obtain ⟨i,p,t⟩ := z.small c m
    exact ⟨i,⟨p.1,p.2.trans h.le⟩,t⟩
  agree := id

omit [Serre.Available] in
lemma fits (hi : A.Fits β g F i) : A'.Fits β g F' i := h.sub.apt hi

lemma walk [Theme.GrowLaw] (l : D.BasicLaw) {i' : S.Pad U}
    (hi : A.Fits β g F i) (hj : A.Fits β g F i') (t : i.tempo ≤ i'.tempo) :
    D.walk x A g F i i' = D.walk x A' g F' i i' := by
  have v := h.left.tracks l
  have v' := h.right.tracks l
  rw [v.eq hi hj t,v'.eq (h.fits hi) (h.fits hj) t]
  exact v.valid.travel_mono v'.valid h.sub hi hj t

end Stretch
end Years

namespace Shift.Delivers

variable (h : k.Delivers p q s B g F i j a)
include h

lemma pal : g ⊆ i.pal ∧ i.pal ⊆ F :=
  let ⟨_,_,_,_, _,u,_,_,_⟩ := h
  u.fits.pal

lemma rolled : i.tempo.roll b ≤ j.tempo :=
  let ⟨_,_,_,_, _,_,_,t,_⟩ := h
  t

lemma stretch [Theme.GrowLaw] [CableKit] {B' : T.Patch} {F' : Face}
    {j' : T.Pad V} {a' : ℝ} (l : D.Law)
    (h' : k.Delivers p q s B' g F' i j' a') (e : y.Stretch γ q s B B' g F F')
    (ti : γ.time (i.tempo.roll b))
    (hj : B.Fits γ g F j) (hj' : B'.Fits γ g F' j') (t : j.tempo ≤ j'.tempo) :
    D.dispatch k B g F i j ≫ D.walk y B' g F' j j' =
      D.dispatch k B' g F' i j' := by
  have d := h.board
  have f : B.Fits γ g F (i.roll b (k.board B i)) := Theme.Patch.fits h.pal ti d.ok
  have d' : k.Boarded B' i (k.board B i) := ⟨(e.fits f).works,d.links⟩
  rw [h.eq l d,h'.eq l d',Category.assoc, e.walk l.toBasicLaw f hj h.rolled,
    (e.right.tracks l.toBasicLaw).comp (e.fits f) (e.fits hj) hj' h.rolled t]

end Shift.Delivers
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
