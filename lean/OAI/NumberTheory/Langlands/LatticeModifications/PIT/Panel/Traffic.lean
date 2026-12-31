module

import OAI.NumberTheory.Langlands.Active.ActiveBasic

import OAI.NumberTheory.Langlands.StringDiagramTactic

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard.Safety
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Carrying panel operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Panel

open Supply Stamping Mirror Car
open scoped Ac
variable {B : Bench} {r : Graded B.N Grade}
variable {a b c d i j k l m : Grade} {X Y : B.N}
abbrev Auto (r : Graded B.N Grade) (a : Grade) (X : B.N) := Car r B.A a X X
@[instance_reducible]
def fuse (f : Auto r a X) (g : Auto r b Y) (e : a + b = c) : Auto r c (X ⊗ₒ Y) :=
  (f.whiskR Y).thenTo (g.whiskL X) e

lemma fuse_seq
    {f : Auto r a X} {g : Auto r b Y} {f' : Auto r c X} {g' : Auto r d Y}
    (e : a+b=i) (h : c+d=j) (s : i+j=m)
    (t : a+c=k) (u : b+d=l) (v : k+l=m)
    (commute : B.A.Commute f'.arr g.arr) :
    (fuse f g e).thenTo (fuse f' g' h) s =
      fuse (f.thenTo f' t) (g.thenTo g' u) v := by
  subst i j k l
  unfold fuse
  rw [thenTo_assoc _ _ _ _ _ rfl ((add_assoc ..).symm.trans s),
    ← thenTo_assoc (whiskL X g) _ _ rfl (add_assoc ..) rfl rfl,
    ← interchange f' g (add_comm ..) rfl commute,
    thenTo_assoc (whiskR f' Y) _ _ _ _ rfl (show c+(b+d)=b+(c+d) by abel),
    whiskL_thenTo, whiskR_thenTo, ← thenTo_assoc _ _ _ rfl v]

abbrev auto {A : Tokens} (f : Mor X (r.v (deg A) ⊗ₒ X)) : Auto r (deg A) X :=
  Car.mk (B.F.map (f ≫ₐ (tBraid ..).hom))

lemma auto_still : auto (still r X) =
    (Car.pure _ _ (aid _)).regrade deg_empty.symm := by
  have h (d : Grade) (e : 0 = d) :
      Car.mk (B.F.map (((tLUnit X).inv ≫ₐ
        castArrow rfl (congrArg r.v e) r.unit.hom ▷ₐ X) ≫ₐ (tBraid ..).hom)) =
          (Car.pure r B.A (aid _)).regrade e := by
    cases e
    apply Car.ext
    rw [regrade_rfl, arr_pure, Graded.eta_hom, Mor.aid_seq, Car.arr_mk]
    congr 1
    change ((_ ≫ₐ r.unit.hom ▷ₐ X) ≫ₐ _) = _
    strings!
  exact h _ _

lemma auto_wrap {U V W : Tokens}
    (f : Mor X (r.v (deg U) ⊗ₒ X)) (g : Mor Y (r.v (deg V) ⊗ₒ Y)) (e : deg U + deg V = deg W) :
    auto (wrap f g W) = fuse (auto f) (auto g) e := by
  apply Car.ext
  rw [fuse, Car.pair]
  simp only [auto, arr_mk, B.A.wl_passive, B.A.wr_passive, ← B.F.map_seq]
  congr 1
  simp only [wrap, Palet.swim, Palet.plug, collect, Graded.book, dite_eq_left e]
  strings!

lemma auto_commute {U : Tokens}
    (f : Mor X (r.v (deg U) ⊗ₒ X)) (g : Auto r b Y) :
    B.A.Commute (auto f).arr g.arr := by
  unfold Active.Commute
  simp only [auto, arr_mk, B.A.wr_passive]
  exact (B.A.wl_natural ..).symm

section
variable {I : Type} {M : Machine I} {G : Guard M} {n : I}

lemma fuse_accept {X Y : M.N n} (h : G.Coherent n)
    {f : Auto (M.R n) a X} {g : Auto (M.R n) b Y} (e : a+b=c)
    (hf : G.accepts n f) (hg : G.accepts n g) :
    G.accepts n (fuse f g e) := by
  refine h.seq ?_ (h.whisk hg _) e
  have q : f.whiskR Y =
      ((Car.pure _ _ ((M.bench n).F.map (tBraid ..).hom)).thenTo
        (f.whiskL Y) (zero_add a)).thenTo
          (Car.pure _ _ ((M.bench n).F.map (tBraid ..).inv)) (add_zero a) := by
    apply Car.ext
    rw [whiskR, arr_mk, arr_thenTo, act_pure,
      arr_thenTo, arr_pure, Mor.seq_assoc ((M.bench n).F.map _),
      eta_act, Mor.seq_assoc, (M.bench n).A.wr_passive]
  rw [q]
  exact h.seq (h.seq (h.braid ..).1 (h.whisk hf _) _) (h.braid ..).2 _

end

set_option backward.isDefEq.respectTransparency.types false in
lemma arrow_seq {A : Tokens} (v : r.Mover A) (p q : Bool) (h : p = false ∨ q = false)
    (e : deg (pay A p) + deg (pay A q) = deg (pay A (p || q))) :
    (auto (arrow v p)).thenTo (auto (arrow v q)) e = auto (arrow v (p || q)) := by
  rcases h with rfl|rfl
  · change (auto (still r _)).thenTo _ _ = auto (arrow v q)
    rw [auto_still, regrade_thenTo, id_thenTo]
  · cases p
    · change thenTo _ (auto (still r _)) _ = auto (arrow v false)
      rw [auto_still, thenTo_regrade, thenTo_id]
    · change thenTo _ (auto (still r _)) _ = auto (arrow v true)
      rw [auto_still, thenTo_regrade, thenTo_id]

lemma accept_still {I : Type} {M : Machine I} {G : Guard M} {n : I}
    (h : G.Coherent n) (X : M.N n) :
    G.accepts n (auto (still (M.R n) X)) := by
  have a (d : Grade) (e : 0 = d) :
      G.accepts n ((Car.pure _ _ (aid ((M.bench n).F X))).regrade e) := by
    cases e; exact h.id X
  rw [auto_still]
  exact a _ _

end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
