module

public import OAI.NumberTheory.Langlands.LatticeModifications.HangarFlash

/-!
# Glinting kites

Transfer joint leg/depth test along matched gear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

namespace ridge
variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (p : I → Film)
variable (Y : ∀ i, (p i).C)

def pulse : Mor (seat U p Y) (seat U p Y) :=
  fly fun i => (p i).depth _

lemma level_zero : level U p Y 0 = aid _ :=
  ULPlan.map_aid ..

lemma level_succ (k) : level U p Y (k+1) = pulse U p Y ≫ₐ level U p Y k :=
  ((ridge U p).plan).map_seq (seat U p Y) (seat U p Y) (seat U p Y)
    (fun i => (p i).depth _) (fun i => (p i).force _ k)

end ridge

namespace Hangar
open Coat

lemma joint {C D E : Ac} [Abel C] [Abel D] [Abel E]
    {F : AF C E} {G : AF D E}
    (a : F.Exact) (b : G.Exact) (w : F.Faithful)
    {X Y : C} {S T : D} (i : IsoA (F X) (G S)) (j : IsoA (F Y) (G T))
    {f : Mor X Y} {g : Mor S T}
    {h : Mor Y Y} {k : Mor T T}
    (fg : F.map f ≫ₐ j.hom = i.hom ≫ₐ G.map g)
    (hk : F.map h ≫ₐ j.hom = j.hom ≫ₐ G.map k)
    (top : g.range ⊔ k.range = ⊤) :
    f.range ⊔ h.range = ⊤ := by
  apply w.sub_injective
  apply j.hom_monic.push_injective
  rw [a.sub_sup,a.sub_range,a.sub_range,Mor.push_sup,
    ←Mor.range_seq, ←Mor.range_seq,fg,hk,
    i.hom_epic.range_seq,j.hom_epic.range_seq,
    ←b.sub_range,←b.sub_range,←b.sub_sup,top,
    AF.sub_top,AF.sub_top, Mor.push_top,j.hom_epic.range]

variable [Serre.Available.{0}]
variable {I D ι : Type} {M : Machine I}
variable (o : Office M D) (e : Edict M D ι)
variable {J : I → Heart} {n : Air e.st.U J} {P : Paper M.R}
variable (d : P.Storage) (v : Reading o e n P)
variable (x y : Sheet M.N D) (f : MX M x.box y.box)

abbrev pulse := ridge.pulse e.st.U o.ink (o.obj x.box)
abbrev far := v.read (Hull o e d x)
abbrev beat := v.map (Hull o e d x) (Hull o e d x) (pulse o e x)

variable {K : Type} {U : UFrame K} {p : K → Film}
variable {X Y : ∀ i, (p i).C} (g : ∀ i, Mor (X i) (Y i))

theorem glint {E : Ac.{0}} [Abel E]
    {F : AF n.plan.cat E} {G : AF (ridge U p).plan.cat E}
    (a : F.Exact) (b : G.Exact) (w : F.Faithful)
    (i : IsoA (F (far o e d v x)) (G (ridge.seat U p X)))
    (j : IsoA (F (far o e d v y)) (G (ridge.seat U p Y)))
    (ep : ((haze U p).fuse.map g).Epic)
    (fg : F.map (ZoomMap o e d v x y f) ≫ₐ j.hom = i.hom ≫ₐ G.map (ridge.fly g))
    (beat_sq : F.map (beat o e d v y) ≫ₐ j.hom = j.hom ≫ₐ G.map (ridge.pulse U p Y))
    (showing : (Hull o e d y).Visible P (Hull o e d y) (pulse o e y)) :
    Flash o e d v x y f := by
  have lift (k) :
      (Hull o e d y).Visible P (Hull o e d y)
        (ridge.level e.st.U o.ink (o.obj y.box) k) ∧
      F.map (ZoomLevel o e d v y k) ≫ₐ j.hom = j.hom ≫ₐ G.map (ridge.level U p Y k) := by
    unfold ZoomLevel
    induction k with
    | zero =>
      erw [ridge.level_zero,ridge.level_zero,v.map_id,
        AF.map_aid,AF.map_aid,Mor.seq_aid,Mor.aid_seq]
      exact ⟨Strip.visible_id .., rfl⟩
    | succ k ih =>
      rw [ridge.level_succ,ridge.level_succ]
      refine ⟨showing.seq ih.1, ?_⟩
      erw [v.map_seq showing ih.1,AF.map_seq,AF.map_seq,Mor.seq_assoc,ih.2,
        ←Mor.seq_assoc,beat_sq,Mor.seq_assoc]
  intro k
  exact ⟨(lift k).1,joint a b w i j fg (lift k).2 (ridge.soar_level g ep k)⟩

end Hangar
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

