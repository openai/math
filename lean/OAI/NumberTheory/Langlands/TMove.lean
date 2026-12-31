module

public import OAI.NumberTheory.Langlands.Cuts.TExact.TExactCoh
public import OAI.NumberTheory.Langlands.ActionA.CoherentOn
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.AF.Untri

/-! # Module structure on cohomology -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.CategoryTheory
open scoped Ac

variable {C : TriCat.{0}}

namespace Cuts.TExact

variable {P : Cuts C} {p : ℝ} {F G K : C ⥤ C}
  (h : TExact P p P p F) (k : TExact P p P p G)
  (r : TExact P p P p K)

include h k in
lemma combine : TExact P p P p (F ⋙ G) :=
  ⟨h.exact.comp k.exact, fun _ i => k.band (h.band i)⟩

lemma atH_combine (x) :
    ((h.combine k).atH x).hom = G.map (h.atH x).hom ≫ (k.atH _).hom := by
  have e : ((h.combine k).atUp x).hom = G.map (h.atUp x).hom ≫ (k.atUp _).hom := by
    apply P.inc_ext p ((h.combine k).high (P.upper_high p x))
    erw [atUp_inc, Category.assoc, atUp_inc, ← G.map_comp, atUp_inc]
    rfl
  apply (h.combine k).proj_ext (P.H p _).2.2
  erw [proj_atH, e, Category.assoc, ← proj_atH, Functor.comp_map, ← Category.assoc (G.map (F.map _)),
    ← G.map_comp, h.proj_atH, G.map_comp, Category.assoc]

lemma assoc (a : F ⋙ G ⟶ K) (x) :
    G.map (h.atH x).hom ≫ (k.atH _).hom ≫ (P.Hmap p (a.app x)).unheart =
      a.app _ ≫ (r.atH x).hom := by
  erw [← Category.assoc, ← h.atH_combine, (h.combine k).atH_trans r]


lemma neutral (a : F ⟶ 𝟭 C) (x) :
    (h.atH x).hom ≫ (P.Hmap p (a.app x)).unheart = a.app _ := by
  have e : (h.atUp x).hom ≫ P.upperMap p (a.app x) = a.app _ := by
    apply P.inc_ext p (h.high (P.upper_high p x))
    rw [Category.assoc,P.upperMap_inc,← Category.assoc,atUp_inc,a.naturality]
    rfl
  apply h.proj_ext (P.H p x).2.2
  erw [← Category.assoc,proj_atH,Category.assoc,P.Hproj_nat,← Category.assoc,e,a.naturality]
  rfl

end Cuts.TExact

def AT.outer {f g : AF C.ac C.ac} (t : AT f g) : f.untri ⟶ g.untri where
  app x := (t.app (C.pack x)).untri
  naturality _ _ v := t.natural (C.packMor v)

namespace Cuts

variable (P : Cuts C) (p : ℝ)
  {A : Ac.{0}} [Tensor A] (T : ActionA C.ac A)
  (t : ∀ a, TExact P p P p (T.right a).untri)

abbrev core := (P.coh p).seq (P.heartIncl p)


def repIso {X Y : C} (e : X ≅ Y) : IsoA (C.pack X) (C.pack Y) :=
  ⟨C.packMor e.hom,C.packMor e.inv,e.hom_inv_id,e.inv_hom_id⟩

variable {P p T}

def transit (X a) : IsoA (T (P.core p X) a) (P.core p (T X a)) :=
  repIso ((t a).atH (C.unpack X))

def coreMove : T.ModData T (P.core p) where
  move := transit t
  natural {x y a b} f g := by
    have nf :
        T.map ((P.core p).map f) (aid a) ≫ₐ (transit t y a).hom =
          (transit t x a).hom ≫ₐ (P.core p).map (T.map f (aid a)) :=
      (t a).atH_nat f.untri
    have ng :
        T.map (aid (P.core p y)) g ≫ₐ (transit t y b).hom =
          (transit t y a).hom ≫ₐ (P.core p).map (T.map (aid y) g) :=
      (t a).atH_trans (t b) (T.rightAT g).outer (C.unpack y)
    have w := (T.map_seq ((P.core p).map f) (aid _) (aid a) g)
    rw [Mor.seq_aid,Mor.aid_seq] at w
    rw [w,Mor.seq_assoc,ng,← Mor.seq_assoc,nf,Mor.seq_assoc,← AF.map_seq,
      ← T.map_seq,Mor.seq_aid,Mor.aid_seq]
  assoc x a b :=
    (t a).assoc (t b) (t _) (T.assocAI a b).hom.outer (C.unpack x)
  unit x := (t _).neutral T.unitAI.hom.outer (C.unpack x)

end Cuts
end OAI.NumberTheory.Langlands
