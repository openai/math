module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Chorus
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Flash

/-!
# Adding flashes

Gatherers and acceleration witnesses through finite sums.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {J : Type} [Finite J]

namespace Rolling

variable {E : I → Ac.{0}} [∀ i, Abel (E i)] (P : ULPlan U E) (x : J → P.cat)

lemma ok : P.ok (fun i => bipro fun j => (x j).rep i) := by
  let b := fun i => (P.eval i).biproIso (fun j => P.repr (x j))
  exact P.ok_epic (fun i => (b i).hom) (fun i => (b i).hom_epic)
    (bipro (fun j => P.repr (x j))).2

abbrev raw := P.obj _ (ok P x)
abbrev early := P.q (bipro (fun j => P.repr (x j)))

def iso : IsoA (bipro x) (raw P x) :=
  (P.q.biproIso (fun j => P.repr (x j))).symm.trans (P.iso (early P x) _
    (fun i => (P.eval i).biproIso (fun j => P.repr (x j))))

def proj (j : J) : Mor (raw P x) (x j) :=
  P.map _ _ (fun i => bipro.proj (fun j => (x j).rep i) j)

lemma eq_proj (j : J) : (iso P x).hom ≫ₐ proj P x j = bipro.proj x j := by
  change ((P.q.biproIso _).inv ≫ₐ P.map _ _ _) ≫ₐ P.map _ _ _ = _
  erw [Mor.seq_assoc, ← ULPlan.map_seq]
  refine Eq.trans (congrArg (_ ≫ₐ ·) ?_) (P.q.biproIso_inv_proj _ j)
  change _ = P.map (early P x) (x j)
    (fun i => (P.eval i).map (bipro.proj (fun j => P.repr (x j)) j))
  exact P.map_congr _ _ fun i => (P.eval i).biproIso_hom_proj _ j

lemma proj_ext {X : P.cat} {f g : Mor X (raw P x)}
    (h : ∀ j, f ≫ₐ proj P x j = g ≫ₐ proj P x j) : f = g := by
  apply (iso P x).inv_isIso.cancel_right.mp
  refine bipro.ext_in fun j => ?_
  rw [← eq_proj, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom_seq, h]

variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C} {P}
    {f : J → ∀ i, AF (C i).triCat.ac (E i)}
    (g : ∀ j, K.Gather P (f j))

abbrev get := afSum (fun j => (g j).get)
abbrev pieces (X : K.pre.Obj) := fun j => (g j).raw X

def read (X : K.pre.Obj) :
    IsoA (get g (K.cat.triCat.pack (K.ob X))) (raw P (pieces g X)) :=
  (bipro.iso (fun j => (g j).app X)).trans (iso P (pieces g X))

lemma read_proj (X : K.pre.Obj) (j) :
    (read g X).hom ≫ₐ proj P (pieces g X) j =
      bipro.proj _ j ≫ₐ ((g j).app X).hom := by
  change (bipro.map _ ≫ₐ _) ≫ₐ _ = _
  rw [Mor.seq_assoc, eq_proj, bipro.map_proj]

abbrev view (f : J → ∀ i, AF (C i).triCat.ac (E i)) (i : I) :=
  afSum (fun j => f j i)

lemma through {X Y : K.pre.Obj}
    (a : ∀ i, Mor ((C i).triCat.pack (X.1 i)) ((C i).triCat.pack (Y.1 i))) (j) :
    P.map (raw P (pieces g X)) (raw P (pieces g Y))
        (fun i => (view f i).map (a i)) ≫ₐ proj P _ j =
      proj P _ j ≫ₐ P.map _ (pieces g Y j) (fun i => (f j i).map (a i)) := by
  unfold proj
  rw [← ULPlan.map_seq, ← ULPlan.map_seq]
  exact P.map_congr _ _ fun _ => bipro.map_proj _ j

abbrev sum : K.Gather P (view f) where
  get := get g
  ok X := ok P (pieces g X)
  app := read g
  natural {X Y} a := by
    refine proj_ext P (pieces g Y) fun j => ?_
    change (bipro.map _ ≫ₐ _) ≫ₐ _ = _
    erw [Mor.seq_assoc, read_proj, ← Mor.seq_assoc, bipro.map_proj,
      Mor.seq_assoc, (g j).natural a]
    symm
    erw [Mor.seq_assoc (read g X).hom, through, ← Mor.seq_assoc, read_proj, Mor.seq_assoc]
    rfl

end Rolling

section
variable {C D E L : Ac.{0}} {u : J → AF C E} {v : J → AF D L}
    {f : AF C D} {p : AF E L}
    (t : ∀ j, AI ((u j).seq p) (f.seq (v j)))

def sumSquare : AI ((afSum u).seq p) (f.seq (afSum v)) where
  app X := multi p (fun j => (t j).app X)
  natural {X Y} a := by
    refine bipro.ext_in fun j => ?_
    change (p.map (bipro.map _) ≫ₐ _) ≫ₐ _ = (_ ≫ₐ bipro.map _) ≫ₐ _
    erw [Mor.seq_assoc, multi_proj,
      ← Mor.seq_assoc, ← p.map_seq, bipro.map_proj, p.map_seq, Mor.seq_assoc, (t j).natural a]
    symm
    erw [Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc, multi_proj, Mor.seq_assoc]
    rfl

end

namespace Flash
open Pocket Recast Reel Rolling

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {E : Ac.{0}} [Abel E] [Measured E]
    {F : AF (world U H) E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : DGCat.{0}} [Stable C] {x : Player (unit d r) C.triCat.ac}
    {K : BUP U (fun _ => C)}
    {m : Reel x K} {z : Recast F} {a : J → Eyeline x}
    (t : ∀ j, Flash m z (a j))

abbrev groupVia := fun j => (t j).via

def add : Flash m z (Eyeline.sum a) where
  via := Rolling.sum (groupVia t)
  square := sumSquare (fun j => (t j).square)

lemma roll_proj {X : C.triCat.ac} {Y : Film K}
    (e : IsoA (m.acc X) Y.get) (j) :
    ((add t).roll e).hom ≫ₐ proj _ (pieces (groupVia t) Y.pre) j =
      z.loc.map (bipro.proj (fun j => (a j).view X) j) ≫ₐ ((t j).roll e).hom := by
  change ((multi _ _).hom ≫ₐ bipro.map _ ≫ₐ (read _ _).hom) ≫ₐ _ = _
  erw [Mor.seq_assoc, Mor.seq_assoc _ (Rolling.read _ _).hom, read_proj, ← Mor.seq_assoc (bipro.map _),
    bipro.map_proj, Mor.seq_assoc (bipro.proj _ _), ← Mor.seq_assoc (multi _ _).hom,
    multi_proj, Mor.seq_assoc]
  rfl

lemma speed_proj (j) :
    (add t).speed.hom ≫ₐ proj _ (pieces (groupVia t) m.naked.pre) j =
      z.loc.map (F.map (Eyeline.projWire a j)) ≫ₐ (t j).speed.hom := by
  unfold speed
  simp only [IsoA.trans_hom, AF.iso_hom]
  erw [Mor.seq_assoc, roll_proj, ← Mor.seq_assoc, ← z.loc.map_seq, Eyeline.naked_proj,
    z.loc.map_seq, Mor.seq_assoc]

lemma upright_add (leg : z.Legal r) (h : ∀ j, (t j).Upright) : (add t).Upright := by
  intro s
  refine proj_ext _ (pieces (groupVia t) m.naked.pre) fun j => ?_
  erw [Mor.seq_assoc, speed_proj, ← Mor.seq_assoc, ← z.scalar_nat d r s leg,
    Mor.seq_assoc, h j s]
  symm
  erw [Mor.seq_assoc (add t).speed.hom,
    through (groupVia t) (X := m.naked.pre) (Y := m.naked.pre) (fun i => x.play (s i)) j,
    ← Mor.seq_assoc, speed_proj, Mor.seq_assoc]

end Flash
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
