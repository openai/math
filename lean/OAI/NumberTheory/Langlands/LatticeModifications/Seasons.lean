module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Rise
public import OAI.NumberTheory.Langlands.CollageAction

/-!
# Action across the years
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Heart Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {H : I → Heart}
    {N : Ac.{0}} [Tensor N]

/-- A sequence of actions with converging scale. -/
structure Seasons (U : UFrame I) (H : I → Heart) (N : Ac.{0}) [Tensor N] where
  t (i) : ActionA (H i).C N
  rate : I → N → ℝ
  weight : N → ℝ
  scales (i a) : ((t i).right a).Scales (rate i a)
  tendsto (a) : Tendsto (fun i => rate i a) U.f (𝓝 (weight a))

namespace Seasons

variable (w : Seasons U H N) {a b : N}

lemma rise (a) : Rise U (fun i => (w.t i).right a) (w.weight a) :=
  ⟨_,w.tendsto a,.of_forall fun _ => w.scales _ _⟩

abbrev Coherent := ∀ i, (w.t i).Coherent

local notation "K" => Heart.C (step U H)
local notation "P" => plan U H
variable [Serre.Available.{0}]

@[instance_reducible]
def right (a : N) : AF K K := (w.rise a).functor

lemma right_map (a) (X Y : K) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (right w a).map ((P).map X Y f) =
      (P).map _ _ (fun i => ((w.t i).right a).map (f i)) :=
  (rise w a).map X Y f

def atr (F G : AF K K) (v : ∀ X, Mor (F X) (G X))
    (h : ∀ X Y f, F.map ((P).map X Y f) ≫ₐ v Y = v X ≫ₐ G.map ((P).map X Y f)) :
    AT F G := ⟨v, fun f => (P).natural F G v h f⟩

def air (F G : AF K K) (v : ∀ X, IsoA (F X) (G X))
    (h : ∀ X Y f, F.map ((P).map X Y f) ≫ₐ (v Y).hom = (v X).hom ≫ₐ G.map ((P).map X Y f)) :
    AI F G := ⟨v, fun f => (P).natural F G (fun X => (v X).hom) h f⟩

def slide (g : Mor a b) : AT (right w a) (right w b) :=
  atr _ _ (fun _ => (P).map _ _ fun i => (w.t i).map (aid _) g) (by
    intros
    rw [right_map,right_map,← (P).map_seq,← (P).map_seq]
    exact (P).map_congr _ _ fun i => ((w.t i).rightAT g).natural _)

def join (a b) : AI ((right w a).seq (right w b)) (right w (a ⊗ₒ b)) :=
  air _ _ (fun _ => (P).iso _ _ fun i => (w.t i).assoc _ _ _) (by
    intros
    simp only [AF.seq_obj, AF.seq_map, right_map, ULPlan.iso, ← (P).map_seq]
    apply (P).map_congr
    exact fun i =>
      ((w.t i).assocAI a b).natural _)

def one : AI (right w (tUnit _)) (AF.id K) :=
  air _ _ (fun _ => (P).iso _ _ fun i => (w.t i).unit _) (by
    intros
    simp only [AF.id_obj, AF.id_map, right_map, ULPlan.iso, ← (P).map_seq]
    apply (P).map_congr
    exact fun i => (w.t i).unit_nat _)

@[instance_reducible]
def curried : ActionA.Curried K N where
  shift := right w
  slide := slide w
  join := join w
  unit := one w
  slide_id a := by
    ext X
    simp [slide, atr]
    rw [← (P).map_aid]
    apply (P).map_congr
    exact fun _ => rfl
  slide_seq g h := by
    ext X
    simp only [AT.seq_app,slide, atr,← (P).map_seq]
    exact (P).map_congr _ _ fun i =>
      ((w.t i).left (X.rep i)).map_seq g h
  slide_add g h := by
    ext X
    simp only [AT.add_app,slide, atr,← (P).map_add]
    exact (P).map_congr _ _ fun i => (w.t i).map_add _ g h
  square g h := by
    ext X
    simp only [AF.seq_obj,AT.seq_app,AT.pre_app,AT.post_app,AI.hom_app,join,air,slide, atr,ULPlan.iso,
      right_map,← (P).map_seq]
    apply (P).map_congr
    intro i
    simp only [BiAF.right]
    rw [← Mor.seq_assoc,← (w.t i).map_seq,Mor.aid_seq,Mor.seq_aid,(w.t i).assoc_nat]

@[instance_reducible]
def stage : ActionA K N := (curried w).action

lemma stage_aid {X Y : K} (f : Mor X Y) (a) :
    w.stage.map f (aid a) = (w.right a).map f := (curried w).bi_map_id f a

lemma stage_right (a) : w.stage.right a = w.right a :=
  (P).fun_ext (fun _ => rfl) fun _ _ _ => heq_of_eq (stage_aid w _ _)

lemma stage_scales (a) : (w.stage.right a).Scales (w.weight a) :=
  w.stage_right a ▸ (w.rise a).scales

lemma stage_map (X Y) (f) (g : Mor a b) :
    w.stage.map ((P).map X Y f) g =
      (P).map _ _ (fun i => (w.t i).map (f i) g) := by
  change (slide w g).app X ≫ₐ (w.right b).map _ = _
  rw [right_map]
  simp only [slide, atr]
  rw [← (P).map_seq]
  apply (P).map_congr
  intro i
  simp only [BiAF.right]
  rw [← (w.t i).map_seq,Mor.aid_seq,Mor.seq_aid]

lemma stage_map_aid (X) (g : Mor a b) :
    w.stage.map (aid X) g =
      (P).map _ _ (fun i => (w.t i).map (aid _) g) := by
  rw [← (P).map_aid,stage_map]
  rfl

lemma stage_assoc (X a b) :
    (w.stage.assoc X a b).hom =
      (P).map _ _ (fun i => ((w.t i).assoc _ _ _).hom) := rfl

lemma stage_unit (X) :
    (w.stage.unit X).hom = (P).map _ _ (fun i => ((w.t i).unit _).hom) := rfl

lemma stage_coherent (h : w.Coherent) : w.stage.Coherent where
  pentagon X a b c := by
    simp only [stage_assoc,stage_map,stage_map_aid,← (P).map_seq]
    exact (P).map_congr _ _ fun i => (h i).pentagon (X.rep i) a b c
  triangle X b := by
    simp only [stage_assoc,stage_unit,stage_map,stage_map_aid,← (P).map_seq]
    exact (P).map_congr _ _ fun i => (h i).triangle (X.rep i) b

end Seasons
end OAI.NumberTheory.Langlands.LatticeModifications
