module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk
public import OAI.NumberTheory.Langlands.Probe.Shape
import OAI.NumberTheory.Langlands.DG.SeqUP
import OAI.NumberTheory.Langlands.DG.SeqClient
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.ProbePeak
public import OAI.NumberTheory.Langlands.DG.Quot

/-! # Lifting iso nicks from a hearth presentation -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory DG

variable {M : Type}

lemma Row.reflect_iso {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) {p : C → Prop}
    (b : ∀ X Y, p X → p Y → Function.Bijective (F.map (X := X) (Y := Y)))
    {r q : Row M C} (a : r.Both p) (c : q.Both p)
    (e : Nonempty (r.map F ≅ q.map F)) : Nonempty (r ≅ q) := by
  obtain ⟨i⟩ := e
  have h {r q : Row M C} (a : r.Both p) (c : q.Both p) :
      Function.Bijective ((mapF F).map (X := r) (Y := q)) :=
    map_bijective F ⟨⟨b _ _ a.1 c.1, b _ _ a.1 c.2⟩,
      ⟨b _ _ a.2 c.1, b _ _ a.2 c.2⟩⟩
  obtain ⟨f,u⟩ := (h a c).surjective i.hom
  obtain ⟨g,v⟩ := (h c a).surjective i.inv
  refine ⟨⟨f,g,(h a a).injective ?_,(h c c).injective ?_⟩⟩
  · rw [Functor.map_comp, u, v, i.hom_inv_id, (mapF F).map_id]
  · rw [Functor.map_comp, v, u, i.inv_hom_id, (mapF F).map_id]


variable {R X Z : DGCat.{0}} [Stable R] [Stable X] [Stable Z]
variable {P : Price X.triCat} {j : Enh R X} {Q : Price Z.triCat}

attribute [local irreducible] DGCat.instCategoryObj

section
attribute [local irreducible] Strict.h

lemma Hearth.drop [RoofLaw] (h : Hearth P j)
    {a b : Nick M X Z}
    (u : a.Both (seq.Realizes (P.Pres j) j))
    (v : b.Both (seq.Realizes (P.Pres j) j))
    (e : Nonempty (a.pre j ≅ b.pre j)) :
    Nonempty (a ≅ b) := by
  rw [Nick.pre_eq, Nick.pre_eq] at e
  exact Row.reflect_iso (j.pre Z).h (h.pres.up Z).bijective u v e
end

lemma Hearth.drop_one [RoofLaw] (h : Hearth P j) (c : Q.DirectComplete)
    {a b : Nick M X Z}
    (u : a.Both (fun f => P.MapBounded Q f.h))
    (v : b.Both (fun f => P.MapBounded Q f.h))
    (e : Nonempty (a.pre j ≅ b.pre j)) :
    Nonempty (a ≅ b) :=
  h.drop (u.mono fun _ k => k.realizes_pres h.dc c)
    (v.mono fun _ k => k.realizes_pres h.dc c) e

variable {ι : Type} {d : ι → ℕ}

lemma Hearth.realizes_probe (h : Hearth P j) (c : Q.DirectComplete)
    {F : Enh X (Probe.cat ℚ d Z)}
    (g : ∀ x, P.MapBounded Q (F.h ⋙ Probe.eval ℚ d Z x)) :
    seq.Realizes (P.Pres j) j F := by
  apply seq.realizes_pointwise

  intro i
  refine Price.MapBounded.realizes_pres ?_ h.dc c
  rw [DGCat.Obj.comp_h, Strict.enh_h]
  let p := fun k : (cpx (Probe.Line ℚ d)).Obj =>
    P.MapBounded Q (F.h ⋙ (vert (K := Probe.shape ℚ d) Z k).h)
  have t : (cpx (Probe.Line ℚ d)).triCat.Thick p :=
    Price.MapBounded.thick _ (fun x => (Probe.spec ℚ d).read (F.ob x)) (fun _ _ => rfl)
      (fun x => ((Probe.spec ℚ d).under (F.ob x)).exact)
  exact tw.ι_gen _ t.toStable (fun x => g x.level) i


lemma Hearth.drop_probe [RoofLaw] (h : Hearth P j) (c : Q.DirectComplete)
    {a b : Nick M X (Probe.cat ℚ d Z)}
    (u : ∀ x, a.Both (fun f => P.MapBounded Q (f.h ⋙ Probe.eval ℚ d Z x)))
    (v : ∀ x, b.Both (fun f => P.MapBounded Q (f.h ⋙ Probe.eval ℚ d Z x)))
    (e : Nonempty (a.pre j ≅ b.pre j)) :
    Nonempty (a ≅ b) :=
  h.drop
    ⟨h.realizes_probe c (fun x => (u x).1), h.realizes_probe c (fun x => (u x).2)⟩
    ⟨h.realizes_probe c (fun x => (v x).1), h.realizes_probe c (fun x => (v x).2)⟩ e

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
