module
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Route.Courier
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Paint

/-!
# Routing prints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

namespace Route
variable {x y z x' y' z' : Post M}

variable (U v)

/-- Associator. -/
abbrev join (x y z : Post M) : Route U v ((x.mul y).mul z) (x.mul (y.mul z)) :=
  perm U v fun _ => .assoc ..

lemma join₁ (f : Link v x x') (y z) :
    Trace (join U v x y z) (join U v x' y z) ((f.wr y).wr z) (f.wr (y.mul z)) :=
  .of_forall fun i => PktPerm.assoc_left (f i) (y i) (z i)

lemma join₂ (x) (f : Link v y y') (z) :
    Trace (join U v x y z) (join U v x y' z) ((f.wl x).wr z) ((f.wr z).wl x) :=
  .of_forall fun i => PktPerm.assoc_mid (x i) (f i) (z i)

lemma join₃ (x y) (f : Link v z z') :
    Trace (join U v x y z) (join U v x y z') (f.wl (x.mul y)) ((f.wl y).wl x) :=
  .of_forall fun i => PktPerm.assoc_right (x i) (y i) (f i)

abbrev braid (x y : Post M) : Route U v (x.mul y) (y.mul x) :=
  perm U v fun _ => .braid ..

lemma braid₁ (f : Link v x x') (y) :
    Trace (braid U v x y) (braid U v x' y) (f.wr y) (f.wl y) :=
  .of_forall fun i => PktPerm.braid_left (f i) (y i)

lemma braid₂ (x) (f : Link v y y') :
    Trace (braid U v x y) (braid U v x y') (f.wl x) (f.wr x) :=
  .of_forall fun i => PktPerm.braid_right (x i) (f i)

variable {U v}

/-- Route changes packet by an iso. -/
@[no_expose] def path (a : Route U v x y) : peek U v x ≅ peek U v y where
  hom := fire U a.hom
  inv := fire U a.inv
  hom_inv_id := Month.ext (by
    filter_upwards [ink_comp (fire U a.hom) (fire U a.inv),
      ink_fire (U := U) a.hom, ink_fire (U := U) a.inv,
      a.straight, ink_id (peek U v x)] with i b c d e h
    rw [b,c,d,h,← Mat.eval_seq,e,Mat.eval_id])
  inv_hom_id := Month.ext (by
    filter_upwards [ink_comp (fire U a.inv) (fire U a.hom),
      ink_fire (U := U) a.hom, ink_fire (U := U) a.inv,
      a.back, ink_id (peek U v y)] with i b c d e h
    rw [b,c,d,h,← Mat.eval_seq,e,Mat.eval_id])

lemma Trace.path {a : Route U v x y} {b : Route U v x' y'}
    {f : Link v x x'} {g} (t : Trace a b f g) :
    a.path.hom ≫ fire U g = fire U f ≫ b.path.hom := by
  change fire U a.hom ≫ _ = _ ≫ fire U b.hom
  apply Month.ext
  filter_upwards [t,ink_comp (fire U a.hom) (fire U g),
    ink_comp (fire U f) (fire U b.hom),ink_fire (U := U) a.hom,
    ink_fire (U := U) b.hom,ink_fire (U := U) f,ink_fire (U := U) g]
    with i e h k l m p q
  rw [h,k,l,m,p,q,← Mat.eval_seq,← Mat.eval_seq,e]

lemma clear (a : Route U v x y) (h : Clear U v y) : Clear U v x := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [h,a.straight,a.back] with i b s t
  exact ((len _).iso (Twirl.eval ⟨_,_,s,t⟩)).le.trans b

variable [DG.Db.Law] {X Y : (vista U v).Obj}

def via (a : Route U v x y) (d : Print U v y X) : Print U v x X where
  clear := a.clear d.clear
  dye := (field U v).mapIso a.path ≪≫ d.dye

lemma Trace.via {a : Route U v x y} {b : Route U v x' y'}
    {f : Link v x x'} {g} (t : Trace a b f g)
    {d : Print U v y X} {e : Print U v y' Y} {u} (h : Stroke d e g u) :
    Stroke (a.via d) (b.via e) f u := by
  change (field U v).map (fire U f) ≫ (field U v).map b.path.hom ≫ e.dye.hom =
    ((field U v).map a.path.hom ≫ d.dye.hom) ≫ u
  rw [← Functor.map_comp_assoc,← t.path,Functor.map_comp_assoc,h,Category.assoc]

end Route
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
