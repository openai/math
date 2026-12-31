module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Sponge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Valid.Feed

/-!
Ingredients for sponge assembly across a family of kitchens.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands

open Gr ArithmeticIntersections

variable {R : Arith} [R.Coherent] {E : Base} [E.Valid]
  {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}
  {r : Recipe U g κ} {s : Frame U}
  {w : ℝ} {X : Crumb} {W : Window}

structure Barrel (R : Arith) [R.Coherent] (E : Base) (s : Frame U) (r : Recipe U g κ) where
  o (i : I) : Mill R E (g i) (κ i) (r.J i)
  C : ℝ
  pos : 0 < C
  h (i) : (o i).Valid C
  M : I → ℝ
  modM : Moderate s.M (U.cls M)
  center : s.Center r.J
  haze : ∀ᶠ i in U.f, Nonempty ((o i).Haze (s i) (M i) (r.y i) (r.D i))

namespace Barrel

variable (b : Barrel R E s r)

@[instance_reducible] def V (i : I) : Gr.View E := (b.o i).view (r.label i)

abbrev H (i) := (b.o i).Haze (s i) (b.M i) (r.y i) (r.D i)

open Classical in
def env : Envelope b.V where
  y w i := if h : Nonempty (b.H i) then (b.h i).puff h.some w else Score.constant 0

abbrev grow (X : Crumb) := X.relax crumb_le

def sponge : Sponge r b.V where
  E := b.env
  k c := c + 2
  dry w X i := (b.o i).dry w (grow X)
  wet w X W i := (b.o i).wet w (grow X) W

lemma puffy (hw : 0 < w) :
    ∀ᶠ i in U.f, Mill.high (r.J i) w ∧
      ∃ h : b.H i, ∀ u, b.env.y u i = (b.h i).puff h u := by
  filter_upwards [b.haze,b.center.width_gt hw] with i hi hh
  refine ⟨hh,hi.some, fun u => ?_⟩
  exact dite_eq_left hi

omit [E.Valid] in
theorem exists_barrel (o : ∀ i, Mill R E (g i) (κ i) (r.J i))
    {C} (hp : 0 < C) (h : ∀ i, (o i).Valid C) (hr : r.Good s) :
    Nonempty (Barrel R E s r) := by
  obtain ⟨M,ht,ha⟩ := hr.y
  obtain ⟨N,_,hd⟩ := hr.d
  refine ⟨⟨o,C,hp,h,M,ht,hr.center,?_⟩⟩
  filter_upwards [ha,hd,s.large] with i hi hd hl
  exact (h i).haze hi hd.1 hd.2 hl

end Barrel
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
