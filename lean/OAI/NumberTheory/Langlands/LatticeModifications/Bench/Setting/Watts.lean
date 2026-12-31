module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting
public import OAI.NumberTheory.Langlands.CollageAction

/-! # Passive action after taking a step -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts

open scoped Ac
open Thread

variable {I : Type} {U : UFrame I} {B : I → Bench} {s : Setting U B}
  [Serre.Available.{0}]
  (w : s.Watts) {a b : thread U B}

lemma right_map (a) (X Y : s.E) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (right w a).map (s.plan.map X Y f) =
      s.plan.map _ _ (fun i => ((w i).T.right (a.1 i)).map (f i)) :=
  (rise w a).map X Y f

local notation "π" => fiber U B
local notation "T" i:arg => Eye.Power.T (w i)

def atr (F G : AF s.E s.E) (v : ∀ X, Mor (F X) (G X))
    (h : ∀ X Y f, F.map (s.plan.map X Y f) ≫ₐ v Y = v X ≫ₐ G.map (s.plan.map X Y f)) :
    AT F G := ⟨v, fun f => s.plan.natural F G v h f⟩

def air (F G : AF s.E s.E) (v : ∀ X, IsoA (F X) (G X))
    (h : ∀ X Y f, F.map (s.plan.map X Y f) ≫ₐ (v Y).hom = (v X).hom ≫ₐ G.map (s.plan.map X Y f)) :
    AI F G := ⟨v, fun f => s.plan.natural F G (fun X => (v X).hom) h f⟩

def slide (g : Mor a b) : AT (right w a) (right w b) :=
  atr _ _ (fun _ => s.plan.map _ _ fun i => (T i).map (aid _) ((π i).map g)) (by
    intros
    rw [right_map,right_map,← s.plan.map_seq,← s.plan.map_seq]
    exact s.plan.map_congr _ _ fun i => ((T i).rightAT ((π i).map g)).natural _)

def join (a b) : AI ((right w a).seq (right w b)) (right w (a ⊗ₒ b)) :=
  air _ _ (fun _ => s.plan.iso _ _ fun i => (T i).assoc _ _ _) (by
    intros
    simp only [AF.seq_obj, AF.seq_map, right_map, ULPlan.iso, ← s.plan.map_seq]
    apply s.plan.map_congr
    exact fun i =>
      ((T i).assocAI (a.1 i) (b.1 i)).natural _)

def one : AI (right w (tUnit _)) (AF.id s.E) :=
  air _ _ (fun _ => s.plan.iso _ _ fun i => (T i).unit _) (by
    intros
    simp only [AF.id_obj, AF.id_map, right_map, ULPlan.iso, ← s.plan.map_seq]
    apply s.plan.map_congr
    exact fun i => (T i).unit_nat _)

@[instance_reducible]
def curried : ActionA.Curried s.E (thread U B) where
  shift := right w
  slide := slide w
  join := join w
  unit := one w
  slide_id a := by
    ext X
    simp [slide, atr]
    rw [← s.plan.map_aid]
    apply s.plan.map_congr
    exact fun i => (T i).map_aid _ _
  slide_seq g h := by
    ext X
    simp only [AT.seq_app,slide, atr,← s.plan.map_seq]
    exact s.plan.map_congr _ _ fun i =>
      ((T i).left (X.rep i)).map_seq ((π i).map g) ((π i).map h)
  slide_add g h := by
    ext X
    simp only [AT.add_app,slide, atr,← s.plan.map_add]
    exact s.plan.map_congr _ _ fun i => (T i).map_add _ ((π i).map g) ((π i).map h)
  square g h := by
    ext X
    simp only [AF.seq_obj,AT.seq_app,AT.pre_app,AT.post_app,AI.hom_app,join,air,slide, atr,ULPlan.iso,
      right_map,← s.plan.map_seq]
    apply s.plan.map_congr
    intro i
    simp only [BiAF.right]
    rw [← Mor.seq_assoc,← (T i).map_seq,Mor.aid_seq,Mor.seq_aid,(T i).assoc_nat]
    rfl

@[instance_reducible]
def stage : ActionA s.E (thread U B) := (curried w).action

lemma stage_aid {X Y : s.E} (f : Mor X Y) (a) :
    w.stage.map f (aid a) = (w.right a).map f := (curried w).bi_map_id f a

lemma stage_right (a) : w.stage.right a = w.right a :=
  s.plan.fun_ext (fun _ => rfl) fun _ _ _ => heq_of_eq (stage_aid w _ _)

lemma stage_scales (a) : (w.stage.right a).Scales (wt a) :=
  w.stage_right a ▸ w.scales a

lemma stage_map (X Y) (f) (g : Mor a b) :
    w.stage.map (s.plan.map X Y f) g =
      s.plan.map _ _ (fun i => (T i).map (f i) ((π i).map g)) := by
  change (slide w g).app X ≫ₐ (w.right b).map _ = _
  rw [right_map]
  simp only [slide, atr]
  rw [← s.plan.map_seq]
  apply s.plan.map_congr
  intro i
  simp only [BiAF.right]
  rw [← (T i).map_seq,Mor.aid_seq,Mor.seq_aid]

lemma stage_map_aid (X) (g : Mor a b) :
    w.stage.map (aid X) g =
      s.plan.map _ _ (fun i => (T i).map (aid _) ((π i).map g)) := by
  rw [← s.plan.map_aid,stage_map]
  rfl

lemma stage_assoc (X a b) :
    (w.stage.assoc X a b).hom =
      s.plan.map _ _ (fun i => ((T i).assoc _ _ _).hom) := rfl

lemma stage_unit (X) :
    (w.stage.unit X).hom = s.plan.map _ _ (fun i => ((T i).unit _).hom) := rfl

abbrev Coherent : Prop := ∀ i, (T i).Coherent

lemma stage_coherent (h : w.Coherent) : w.stage.Coherent where
  pentagon X a b c := by
    simp only [stage_assoc,stage_map,stage_map_aid,← s.plan.map_seq]
    exact s.plan.map_congr _ _ fun i => (h i).pentagon (X.rep i) (a.1 i) (b.1 i) (c.1 i)
  triangle X b := by
    simp only [stage_assoc,stage_unit,stage_map,stage_map_aid,← s.plan.map_seq]
    exact s.plan.map_congr _ _ fun i => (h i).triangle (X.rep i) (b.1 i)

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.see_map (s : Setting U B) (g : Mor a b) :
    s.see.map g = s.plan.map _ _ (fun i => (s.eye i).eval.map ((π i).map g)) := rfl

def zipper : (ActionA.regular _).ModData w.stage s.see where
  move x a := w.zip a x
  natural f g := by
    simp only [zip, ULPlan.iso]
    erw [s.see_map,s.see_map,stage_map,← s.plan.map_seq,← s.plan.map_seq]
    exact s.plan.map_congr _ _ fun i => (w i).m.natural ((π i).map f) ((π i).map g)
  unit x := by
    simp only [zip,ULPlan.iso]
    erw [s.see_map,stage_unit,← s.plan.map_seq]
    exact s.plan.map_congr _ _ fun i => (w i).m.unit (x.1 i)
  assoc x a b := by
    simp only [zip,ULPlan.iso]
    erw [s.see_map,stage_assoc,stage_map]
    repeat erw [← s.plan.map_seq]
    exact s.plan.map_congr _ _ fun i => (w i).m.assoc (x.1 i) (a.1 i) (b.1 i)

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts
