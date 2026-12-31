module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sill
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Short-period homes

At a venue, fix a set of full-period generators, and specify a set of
scalar slits in the abelian reader. Consider objects that occupy such
a slit inside such a generator on every live packet. Includes the full
generator (unrestricted slit) as an option. Also tracking `Sill` so
that gates see the same phase bounds as those on the full generators.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {ι : Type} (U : Studio ι) (L : Lab ι) (m : Seal.Mode) (K : Heart)
    (view : AF U.heart.C K.C) (picker : U.seed.Obj → Prop)
    (slits : Set (PIT.Scalar K.C))

def Studio.mullion : Set ((U.stage L).sec m).C.Obj :=
  {v | ∃ (w : U.seed.Obj)
      (i : Mor (((U.stage L).sec m).C.triCat.pack v)
        (((U.stage L).sec m).C.triCat.pack (((U.stage L).gen m).obj w))),
    picker w ∧ Sweep.Sill (C := ((U.stage L).sec m).C.triCat) v (((U.stage L).gen m).obj w) ∧
    ∀ p, U.roll.live w p → ∀ D : Mint K, D.Tails →
      let g : U.Gauge L m K := ⟨view, D⟩
      let f := (g.Γ p).map i
      f.Monic ∧ (f.range = ⊤ ∨ ∃ r ∈ slits, f.range = (r.app _).range)}

lemma Studio.gen_mem_mullion {w} (hw : picker w) :
    ((U.stage L).gen m).obj w ∈ U.mullion L m K view picker slits := by
  refine ⟨w, aid _, hw, Sweep.Sill.iso (.refl _), ?_⟩
  intro p _ D _
  dsimp only
  rw [AF.map_aid]
  exact ⟨(Mor.IsIso.aid _).monic, Or.inl (Mor.range_aid _)⟩

open _root_.CategoryTheory DG

private lemma follows {A : Ac.{0}} (F : AF A K.C) {X Y Z : A} (e : IsoA X Y) (i : Mor Y Z)
    (p : Sb (F Z) → Prop) (h : (F.map i).Monic ∧ p (F.map i).range) :
    (F.map (e.hom ≫ₐ i)).Monic ∧ p (F.map (e.hom ≫ₐ i)).range := by
  rw [AF.map_seq, show F.map e.hom = (F.iso e).hom from rfl, (F.iso e).hom_epic.range_seq]
  exact ⟨(F.iso e).hom_monic.seq h.1,h.2⟩

set_option backward.isDefEq.lazyProjDelta false in
lemma Studio.iso_mem_mullion {v v'} (h : v ∈ U.mullion L m K view picker slits) (e : v ≅ v') :
    v' ∈ U.mullion L m K view picker slits := by
  obtain ⟨w,i,pk,s,r⟩ := h
  let C := ((U.stage L).sec m).C
  let u : IsoA (C.triCat.pack v') (C.triCat.pack v) := acIso e.symm
  refine ⟨w, u.hom ≫ₐ i, pk, Sweep.Sill.trans (C := ((U.stage L).sec m).C.triCat)
    (y := v) (Sweep.Sill.iso e.symm) s, ?_⟩
  intro p hp D hd
  let g : U.Gauge L m K := ⟨view, D⟩
  exact follows K (g.Γ p) u i
    (fun W => W = ⊤ ∨ ∃ t ∈ slits, W = (t.app _).range) (r p hp D hd)

end OAI.NumberTheory.Langlands.LatticeModifications
