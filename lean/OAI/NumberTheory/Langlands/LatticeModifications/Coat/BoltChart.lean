module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Bolt
public import OAI.NumberTheory.Langlands.LatticeModifications.Apron.ApronStep

/-!
# Bolt comparison underneath the chart

Putting a battery into an apron, comparing to wrapping from outside.
The isomorphism is visible both ways.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open CategoryTheory.Langlands
open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {H : Heart} {e : b.Eye H}
variable {R : Graded b.N G} {c : Coat R} (d : c.Ink b.A)
variable (w : e.Power) (Z : b.N) (P : Apron b.N)

def Ink.Made :=
  ∀ X, d.ok (b.F.map (P.fit X).hom) ∧ d.ok (b.F.map (P.fit X).inv)

theorem issued : d.Made ⟨id,_,tLUnit⟩ :=
  fun _ => ⟨d.lunit _,d.lunit_inv _⟩

namespace Ink

variable {d P}

theorem Made.extend (h : d.Made P) (T) : d.Made (P.extend T) := by
  intro X
  constructor
  · change d.ok (b.F.map ((tAssoc ..).hom ≫ₐ T ◁ₐ (P.fit X).hom ≫ₐ (tBraid ..).hom))
    rw [b.F.map_seq,b.F.map_seq,← b.A.wl_passive]
    exact d.seq (d.assoc ..) (d.seq (d.wl (h X).1 _) (d.braid ..))
  · change d.ok (b.F.map (((tBraid ..).inv ≫ₐ T ◁ₐ (P.fit X).inv) ≫ₐ (tAssoc ..).inv))
    rw [b.F.map_seq,b.F.map_seq,← b.A.wl_passive]
    exact d.seq (d.seq (d.braid_inv ..) (d.wl (h X).2 _)) (d.assoc_inv ..)

theorem Made.step (h : d.Made P) (X) :
    d.ok (b.F.map (P.step X Z).hom) ∧ d.ok (b.F.map (P.step X Z).inv) := by
  constructor
  · change d.ok (b.F.map (((P.fit X).inv ▷ₐ Z ≫ₐ (tAssoc ..).hom) ≫ₐ (P.fit _).hom))
    rw [b.F.map_seq,b.F.map_seq,← b.A.wr_passive]
    exact d.seq (d.seq (d.wr (h X).2 _) (d.assoc ..)) (h _).1
  · change d.ok (b.F.map ((P.fit _).inv ≫ₐ (tAssoc ..).inv ≫ₐ (P.fit X).hom ▷ₐ Z))
    rw [b.F.map_seq,b.F.map_seq,← b.A.wr_passive]
    exact d.seq (h _).2 (d.seq (d.assoc_inv ..) (d.wr (h X).1 _))

end Ink

variable (X : b.N)

private theorem step_nat {T T' : b.N} (f : Mor T T') :
    ((P.plug X) ◁ₐ f) ▷ₐ Z ≫ₐ ((P.extend T').step X Z).hom =
      ((P.extend T).step X Z).hom ≫ₐ P.plug (X ⊗ₒ Z) ◁ₐ f := by
  rw [Apron.step_extend,Apron.step_extend,← Mor.seq_assoc,tSwapRight_nat,
    Mor.seq_assoc,tMap_aid,wl_seq_wr,Mor.seq_assoc,wr_seq_wl]

/-- Wrapping and inserting agree on annual eye objects. -/
abbrev insertStep :=
  (w.move (P.plug X) Z).trans (e.eval.iso (P.step X Z))

local notation "D" => w.T.right Z

theorem insert_step {T T' : b.N} (f : Mor T T') :
    (D).map (e.eval.map (P.plug X ◁ₐ f)) ≫ₐ (insertStep w Z (P.extend T') X).hom =
      (insertStep w Z (P.extend T) X).hom ≫ₐ e.eval.map (P.plug (X ⊗ₒ Z) ◁ₐ f) := by
  change _ ≫ₐ (w.move _ _).hom ≫ₐ e.eval.map _ =
    ((w.move _ _).hom ≫ₐ e.eval.map _) ≫ₐ _
  rw [← Mor.seq_assoc,w.wr_eq,e.active.wr_passive,Mor.seq_assoc,
    Mor.seq_assoc, ← e.eval.map_seq,step_nat,← e.eval.map_seq]

private theorem cospan_eq {C : Ac.{0}} [Abel C] {B V A : C}
    (p : Mor B A) (i : Mor V A) (hp : p.Epic) (hi : i.Monic) :
    cospan p i hp hi = (Sq.epi p hp).seq (Sq.mono i hi) := by
  ext
  simp [cospan_has,Sq.seq_has]

private theorem cospan_has_map {C C' : Ac.{0}} [Abel C] [Abel C'] {B V A : C}
    {p : Mor B A} {i : Mor V A} {hp hi} {F : AF C C'} (h : F.Exact) {x y} :
    (h.sq (cospan p i hp hi)).has x y ↔ F.map i y = F.map p x := by
  rw [cospan_eq,h.sq_seq,h.sq_epi,h.sq_mono]
  simp [Sq.seq_has]

variable (g : G)

private theorem chart_step {x y} :
    (Mount.bolt w Z (c.plate e (P.plug X) g)).q.has x y ↔
      (c.plate e (P.plug (X ⊗ₒ Z)) g).q.has
        (e.eval.map ((P.extend (c.B.v g)).step X Z).hom x)
        ((insertStep w Z (P.extend (R.v g)) X).hom y) := by
  simp only [Mount.bolt_has,plate,Negative,chart,cospan_has_map,cospan_has]
  rw [← (insertStep w Z (P.extend (c.A.v g)) X).hom_monic.eq_iff,
    ← Mor.seq_apply, ← Mor.seq_apply _ (insertStep ..).hom,
    insert_step,insert_step,Mor.seq_apply,Mor.seq_apply]
  simp [insertStep]

theorem ink_step (h : d.Made P) :
    let m := Mount.bolt w Z (c.plate e (P.plug X) g)
    let n := c.plate e (P.plug (X ⊗ₒ Z)) g
    let u := insertStep w Z (P.extend (R.v g)) X
    d.Visible m n u.hom ∧ d.Visible n m u.inv := by
  obtain ⟨a,t⟩ := (h.extend (c.B.v g)).step Z X
  refine ⟨⟨_,a,fun _ _ => (chart_step ..).mp⟩,⟨_,t,?_⟩⟩
  intro x y hxy
  rw [chart_step,e.map_passive,← Mor.seq_apply, ← e.eval.map_seq,IsoA.inv_hom]
  rw [AF.map_aid, Mor.aid_apply, ← Mor.seq_apply, IsoA.inv_hom, Mor.aid_apply]
  exact hxy

end OAI.NumberTheory.Langlands.LatticeModifications.Coat
