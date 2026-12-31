module

import OAI.NumberTheory.Langlands.DG.TwNatural

public import OAI.NumberTheory.Langlands.LatticeModifications.Clone
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Goal
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Loader

/-!
# Restricting matrix realization along a face inclusion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Shuttle.Pass

open _root_.CategoryTheory DG PIT Supply

variable {I : Type} {M : Machine I} {H : Hedge M} {A : Face}

/-- Change face *and* face-dependent allowed chunks. -/
@[instance_reducible] def bend (H : Hedge M) (A : Face) (w : I → Tokens → Prop) : Hedge M :=
  { H with st.F := A, st.starts := w }

variable {w : I → Tokens → Prop}
variable (u : (bend H A w).Includes (R := M.R) H)

/-- Literal inclusion on raw matrices. -/
abbrev along (v : Viewer M) : Raw (bend H A w) v ⥤ Raw H v :=
  Yard.lift _ _ _ (fun _ => u.grown)

variable {v : Viewer M}

instance : (along u v).Additive :=
  inferInstanceAs ((Yard.lift H.st.U v H.region
    (show (bend H A w).Grown ≤ H.Grown from fun _ => u.grown)).Additive)

private theorem catch_map {i j : (bend H A w).grove.graph.Obj}
    (e : (bend H A w).grove.graph.edge i j) :
    ((caught (bend H A w) v).post (along u v)).map e =
      (caught H v).map (u.graph.map e) := by
  have f : (u.graph.map e).shoot = e.shoot :=
    funext fun _ => (Car.Twin.refl _).clone_eq
  generalize hx : u.graph.map e = x at *
  obtain ⟨g,h⟩ := x
  change g = _ at f
  subst g
  rfl

private def catchIso : (caught (bend H A w) v).post (along u v) ≅
    (caught H v).pre u.graph :=
  Graph.Rep.isoMk (fun _ => Iso.refl _) (fun e =>
    (Category.comp_id _).trans ((catch_map u e).trans (Category.id_comp _).symm))

variable {D E : DGCat.{0}} {y : H.grove.graph.Rep E.Obj}
  {k : Enh (cpx (Raw H v)) E}

theorem read (r : ReadsRaw y k) :
    ReadsRaw (y.pre u.graph) (k.comp (cpx.map (along u v)).enh) := by
  unfold ReadsRaw
  rw [DGCat.Obj.comp_h, Strict.enh_h, ← Functor.assoc, cpx.ι_map]
  exact ⟨Graph.Rep.isoPost (catchIso u) (cpx.ι _ ⋙ _) ≪≫ Graph.Rep.isoPre r.some _⟩


/-- General raw restriction to a predicate of cells. -/
def cut (k : Enh (cpx (Raw H v)) E) {p} (r : p ≤ H.Grown) :
    Enh (cpx (Yard H.st.U v H.region p)) E :=
  k.comp (cpx.map (Yard.lift _ _ _ r)).enh

theorem cell (B : Crate A) : B.cell (bend H A w) = B.cell H :=
  funext fun _ => propext (and_congr_left (fun _ =>
    ⟨fun g => ⟨g.usage,g.width,g.bound⟩,fun g => ⟨g.usage,g.width,g.bound⟩⟩))

include u in
lemma loose (B : Crate A) : B.cell (bend H A w) ≤ H.Grown :=
  fun _ h => u.grown (B.relax _ (fun _ => id) _ h)

theorem curb [MoritaLaw] [Stable E] {j : Enh (cpx (Raw (bend H A w) v)) D}
    (h : Hinged (bend H A w) v)
    (n : ∀ i j, E.NoNeg (y.obj i) (y.obj j))
    {F : Enh D E}
    (p : ReadsRaw (y.pre u.graph) (F.comp j))
    (q : ReadsRaw y k) (B : Crate A) :
    Nonempty (F.comp (B.restrict (fun _ => id) j) ≅ cut k (loose u B)) := by
  have i := ReadsRaw.unique h (fun _ _ => n _ _) p (read u q)
  let g := (cpx.map (B.pour (bend H A w) v (fun _ => id))).enh
  have e : (cpx.map (Yard.lift H.st.U v H.region (loose u B))).enh = (cpx.map (along u v)).enh.comp g := by
    rw [← Strict.comp_enh]
    rfl
  unfold Crate.restrict cut
  rw [e,← DGCat.Obj.comp_assoc]
  exact ⟨(g.pre _).h.mapIso i.some ≪≫ eqToIso (DGCat.Obj.comp_assoc ..)⟩

end Shuttle.Pass

end OAI.NumberTheory.Langlands.LatticeModifications

