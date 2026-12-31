module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seasons
public import OAI.NumberTheory.Langlands.ActionA.ModData

/-! # Raw sequences in the step action -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seasons
open Heart
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Heart}
    {N : Ac.{0}} [Tensor N]
    [Serre.Available.{0}]
    (w : Seasons U H N)

local notation "P" => plan U H

def sew (X Y : (P).Seq) (u : ∀ i, IsoA ((P).eval i X) ((P).eval i Y)) :
    IsoA X Y where
  hom := (P).seqMor _ _ fun i => (u i).hom
  inv := (P).seqMor _ _ fun i => (u i).inv
  hom_inv := (P).seqMor_ext fun i => (u i).hom_inv
  inv_hom := (P).seqMor_ext fun i => (u i).inv_hom

@[instance_reducible]
def raw : ActionA (P).Seq N where
  obj X a := (P).seqObj _ ((w.rise a).ok X)
  map f g := (P).seqMor _ _ fun i => (w.t i).map (((P).eval i).map f) g
  map_aid _ _ := (P).seqMor_ext fun i => (w.t i).map_aid _ _
  map_seq f h g k := (P).seqMor_ext fun i =>
    (w.t i).map_seq (((P).eval i).map f) (((P).eval i).map h) g k
  add_map f h g := (P).seqMor_ext fun i =>
    (w.t i).add_map (((P).eval i).map f) (((P).eval i).map h) g
  map_add f g h := (P).seqMor_ext fun i =>
    (w.t i).map_add (((P).eval i).map f) g h
  assoc _ a b := sew _ _ fun i => (w.t i).assoc _ a b
  assoc_nat f g h := (P).seqMor_ext fun i =>
    (w.t i).assoc_nat (((P).eval i).map f) g h
  unit _ := sew _ _ fun i => (w.t i).unit _
  unit_nat f := (P).seqMor_ext fun i => (w.t i).unit_nat (((P).eval i).map f)

lemma stage_q {X Y : (P).Seq} {a b} (f : Mor X Y) (g : Mor a b) :
    w.stage.map ((P).q.map f) g = (P).q.map (w.raw.map f g) :=
  w.stage_map _ _ (fun i => ((P).eval i).map f) _

variable {C : Ac.{0}} {t : ActionA C N} {F : AF (plan U H).cat C}
    (m : w.raw.ModData t ((plan U H).q.seq F))

local notation "v" => fun X a => ActionA.ModData.move m (ULPlan.repr (plan U H) X) a

lemma horiz {X Y : (P).cat} (f : Mor X Y) (a) :
    t.map (F.map f) (aid a) ≫ₐ ((v) Y a).hom =
      ((v) X a).hom ≫ₐ F.map (w.stage.map f (aid a)) := by
  refine (P).natural (F.seq (t.right a)) ((w.stage.right a).seq F)
    (fun Z => ((v) Z a).hom) ?_ f
  intro x y g
  change _ = _ ≫ₐ F.map (w.stage.map ((P).q.map ((P).raw x y g)) _)
  rw [w.stage_q]
  exact m.natural _ _

def walk : w.stage.ModData t F where
  move := v
  unit X := m.unit ((P).repr X)
  assoc X a b := m.assoc ((P).repr X) a b
  natural {X Y a b} f g := by
    obtain ⟨x,h⟩ : ∃ x, Y = (P).q x := ⟨(P).repr Y,rfl⟩
    subst Y
    have z :
        t.map (F.map ((P).q.map (aid x))) g ≫ₐ ((v) ((P).q x) b).hom =
        ((v) ((P).q x) a).hom ≫ₐ F.map (w.stage.map ((P).q.map (aid x)) g) := by
      rw [stage_q]
      exact m.natural _ _
    have e := t.map_seq (F.map f) (F.map ((P).q.map (aid x))) (aid a) g
    rw [← F.map_seq,Mor.aid_seq] at e
    rw [AF.map_aid,Mor.seq_aid] at e
    rw [AF.map_aid] at z
    erw [e,Mor.seq_assoc,z,← Mor.seq_assoc,horiz,Mor.seq_assoc,← F.map_seq,
      ← w.stage.map_seq,Mor.aid_seq,Mor.seq_aid]

end OAI.NumberTheory.Langlands.LatticeModifications.Seasons
