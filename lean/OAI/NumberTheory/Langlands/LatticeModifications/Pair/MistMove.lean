module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Aspect
public import OAI.NumberTheory.Langlands.ULPlan.Fun

/-!
# Length-preserving functors applied to mist
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Gauge DG Filter
open scoped Ac

variable {I : Type} (g : Gauge I) {E H : I → Ac.{0}}
  [∀ i, Abel (E i)] [∀ i, Abel (H i)]
  [∀ i, Measured (E i)] [∀ i, Measured (H i)]
  {F : ∀ i, AF (E i) (H i)} (s : ∀ i, (F i).Scales 1)

namespace Gauge

include s in
lemma pass :
    (g.mist E).Pass (g.mist H) (fun i => ((g.mist E).eval i).seq (F i)) where
  ok _ := trivial
  exact := .of_forall fun i => ((g.mist E).eval_exact i).seq (s i).exact
  mass X := by
    refine tendsto_nhds_unique ((g.mist H).tendsto_mass _)
      (((g.mist E).tendsto_seqLength X).congr (fun i => ?_))
    have e := (s i).len_eq ((g.mist E).eval i X)
    change (g.mist E).weight i ((g.mist E).eval i X) =
      (g.mist H).weight i (F i ((g.mist E).eval i X))
    rw [g.mist_weight E (fun i => (g.mist E).eval i X),
      g.mist_weight H (fun i => F i ((g.mist E).eval i X)), e]

variable [Serre.Available.{0}]

@[instance_reducible]
def move : AF (g.space E) (g.space H) :=
  (g.mist E).send _ _ (g.pass s)

lemma move_exact : (g.move s).Exact :=
  (g.mist E).send_exact _ _ _

variable {x y : ∀ i, E i}

lemma move_arrow (f : ∀ i, Mor (x i) (y i)) :
    (g.move s).map (g.arrow f) = g.arrow (fun i => (F i).map (f i)) :=
  (g.mist E).send_map _ _ (g.pass s) (g.obj x) (g.obj y) f

lemma move_sub (u : ∀ i, Sb (x i)) :
    (g.move s).sub (g.sub u) = g.sub (fun i => (F i).sub (u i)) := by
  change _ = g.sub (fun i => ((F i).map (u i).incl).range)
  rw [sub_range, ← g.move_arrow s, ← (g.move_exact s).sub_range, ← sub_range]
  simp only [Sb.range_incl]

end Gauge

variable {g} [Serre.Available.{0}]
variable {x y : ∀ i, E i} {X Y : g.space E}

def Gauge.moveBadge (a : IsoA X (g.obj x)) :
    IsoA ((g.move s) X) (g.obj fun i => F i (x i)) :=
  (g.move s).iso a

lemma Aspect.move {a : IsoA X (g.obj x)} {b : IsoA Y (g.obj y)}
    {m : Mor X Y} {f : ∀ i, Mor (x i) (y i)} (h : Aspect a b m f) :
    Aspect (moveBadge s a) (moveBadge s b)
      ((g.move s).map m) (fun i => (F i).map (f i)) := by
  change (g.move s).map m ≫ₐ (g.move s).map b.hom = (g.move s).map a.hom ≫ₐ _
  rw [← AF.map_seq,h,AF.map_seq,move_arrow]


lemma Aspect.move_raw {b : IsoA Y (g.obj y)} {m : Mor (g.obj x) Y}
    {f : ∀ i, Mor (x i) (y i)} (h : Aspect (.refl _) b m f) :
    Aspect (.refl _) (moveBadge s b)
      ((g.move s).map m) (fun i => (F i).map (f i)) := by
  have t := h.move s
  unfold moveBadge at t
  have e : (g.move s).iso (.refl (g.obj x)) = .refl _ := IsoA.ext ((g.move s).map_aid _)
  rw [e] at t
  exact t

@[instance_reducible]
def Collect.move {C : I → DGCat.{0}} [∀ i, Stable (C i)] {P : BUP.Prices C}
    {B : ∀ i, AF (C i).triCat.ac (E i)} {V : AF (g.world P).ac (g.space E)}
    (v : Collect g P B V) :
    Collect g P (fun i => (B i).seq (F i)) (V.seq (g.move s)) where
  app A := moveBadge s (v.app A)
  natural {A D} f :=
    Aspect.move s (a := v.app A) (b := v.app D) (v.natural f)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
