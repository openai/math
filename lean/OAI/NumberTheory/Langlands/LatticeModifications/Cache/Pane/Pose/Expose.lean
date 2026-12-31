module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pose

/-! Naturality of posed receipts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
    [Serre.Available.{0}] {D : Gleaner x U m}
    {d : Draw x U F m D} {v w : (bill x U F m).seeds.Obj}
    {p p' : (test x U F m).Packet}
    {s t : scanVal x U F m} {i : s ≅ (gen x U F m).obj v} {j : t ≅ (gen x U F m).obj w}
    {a b : Batch (x.machine m).N} {k : Tape (x.machine m) (box x U F m v p) a}
    {r : (see x U F m D p).obj s ≅ photo U (x.lamp m) D a}

attribute [local irreducible] DGCat.instCategoryObj snap

lemma Pose.iso (h : Pose d i k r) : IsIso (snap U (x.lamp m) D k) := by
  obtain ⟨h,e⟩ := h
  rw [← Iso.inv_comp_eq] at e
  rw [← e]; infer_instance

lemma Pose.turn {k' : Tape (x.machine m) (box x U F m w p') b} {r'}
    (h : Pose d i k r) (h' : Pose d j k' r')
    {u} {f} {g}
    (step : ∀ z z', u ≫ (postMeal d j z').hom =
      (postMeal d i z).hom ≫ snap U (x.lamp m) D f)
    (sq : k.seq g = f.seq k') :
    u ≫ r'.hom = r.hom ≫ snap U (x.lamp m) D g := by
  have e := snap_square h.iso h'.iso sq
  obtain ⟨z,hr⟩ := h
  obtain ⟨z',hr'⟩ := h'
  rw [hr,hr',← Category.assoc,step z z',Category.assoc,e,Category.assoc]

lemma Pose.edge {k' : Tape (x.machine m) (box x U F m w p) b} {r'}
    (h : Pose d i k r) (h' : Pose d j k' r') {u e g}
    (step : u ≫ j.hom = i.hom ≫ (gen x U F m).map e)
    (sq : k.seq g = (gesture e p).seq k') :
    (see x U F m D p).map u ≫ r'.hom = r.hom ≫ snap U (x.lamp m) D g := by
  refine h.turn h' (fun z z' => ?_) sq
  simp only [postMeal, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, step, Functor.map_comp,
    Category.assoc, line d e z z', Category.assoc]

lemma Pose.packet (c : (bill x U F m).Cast)
    {k' : Tape (x.machine m) (box x U F m v p') b} {r'}
    (h : Pose d i k r) (h' : Pose d i k' r')
    {f} (step : (prog x U F m).Go false p.val p'.val f)
    {g} (sq : k.seq g = (swipe v p p' f).seq k') :
    bend D s ((prog x U F m).arrow p p' f) ≫ r'.hom = r.hom ≫ snap U (x.lamp m) D g := by
  refine h.turn h' (fun z z' => ?_) sq
  simp only [postMeal, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, leanPacket, Category.assoc, swish d c step z z', Category.assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
