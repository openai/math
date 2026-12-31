module

import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard.Safety
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Closure rules of coherent guards
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {p q r : Batch M.N} {i : I} {G : Guard M}

namespace Guard

theorem accepts_regrade {g h X Y} {a : Car (M.R i) (M.bench i).A g X Y}
    (ea : G.accepts i a) (e : g = h) : G.accepts i (a.regrade e) := by
  subst h; exact ea

theorem Safe.ofEq {x y : Atom (M.N i) Grade} {f}
    (h : G.Safe i f) (e : x.g = y.g) :
    G.accepts i (Ent.ofEq _ _ e f) :=
  accepts_regrade h _

theorem Coherent.sum (h : G.Coherent i) {g X Y} {J : Type*} (s : Finset J)
    (f : J → Car (M.R i) (M.bench i).A g X Y) (a : ∀ j ∈ s, G.accepts i (f j)) :
    G.accepts i (∑ j ∈ s, f j) :=
  Finset.sum_induction f (G.accepts i) (fun _ _ => h.add) (h.zero ..) a

def Good (G : Guard M) (U : UFrame I) :=
  ∀ᶠ i in U.f, G.Coherent i

theorem Good.id (h : G.Good U) (p) :
    G.OK U (MX.id M p) := by
  filter_upwards [h] with i c j k l
  rw [MX.id_val]
  by_cases e : k = l
  · subst l; rw [Mat.id_same]; exact (c.id _).ofEq _
  · rw [Mat.id_ne (h := e)]; exact c.zero ..

namespace OK

variable {f f' : MX M p q}

theorem congr (a : G.OK U f) (e : f.Same U f') : G.OK U f' := by
  filter_upwards [a, e] with i a e j
  rw [← e]; exact a j

variable (h : G.Good U)
include h

theorem zero : G.OK U (0 : MX M p q) := by
  filter_upwards [h] with i c j k l using c.zero ..

theorem add (a : G.OK U f) (b : G.OK U f') : G.OK U (f + f') := by
  filter_upwards [h,a,b] with i c a b j k l using c.add (a ..) (b ..)

theorem smul (a : G.OK U f) (d : ℚ) : G.OK U (d • f) := by
  filter_upwards [h,a] with i c a j k l using c.smul (a ..) d

theorem seq {g : MX M q r} (a : G.OK U f) (b : G.OK U g) : G.OK U (f.seq g) := by
  filter_upwards [h,a,b] with i c a b j k l
  rw [MX.seq_val, Mat.seq_at]
  exact c.sum _ _ fun x _ => c.seq (a j k x) (b j x l) _

theorem wl (a : G.OK U f) (r) : G.OK U (f.wl r) := by
  filter_upwards [h,a] with i c a j
  rintro ⟨u,k⟩ ⟨v,l⟩
  rw [MX.wl_val]
  by_cases e : u = v
  · subst v; rw [Mat.wl_same]; exact accepts_regrade (c.whisk (a j k l) _) _
  · rw [Mat.wl_ne _ _ _ _ e]; exact c.zero ..

end OK
end Guard

namespace Rib

def Guarded (d : Rib p q) (G : Guard M) (U : UFrame I) :=
  ∀ᶠ i in U.f, ∀ k, G.Clear i ((d.val i).iso k)

theorem Guarded.hom {d : Rib p q} (a : d.Guarded G U) (h : G.Good U) :
    G.OK U d.hom := by
  filter_upwards [h,a] with i c a j k l
  change G.accepts i (((d.val i).hom _ _).at k l)
  unfold PktPerm.hom
  by_cases e : (d.val i).reindex k = l
  · subst l; rw [Mat.rows_same]; exact (a k).1.ofEq _
  · rw [Mat.rows_ne _ _ e]; exact c.zero ..

theorem static_hom (d : Rib p q) : d.hom.Static U := by
  refine .of_forall fun i _ k l e => ?_
  apply Mat.rows_ne
  rintro rfl
  exact e ((d.val i).degree k)

theorem Guarded.inv {d : Rib p q} (a : d.Guarded G U) (h : G.Good U) :
    G.OK U d.inv := by
  filter_upwards [h,a] with i c a j k l
  change G.accepts i (((d.val i).inv _ _).at k l)
  unfold PktPerm.inv
  by_cases e : (d.val i).reindex l = k
  · subst k; rw [Mat.cols_same]; exact (a l).2.ofEq _
  · rw [Mat.cols_ne _ _ e]; exact c.zero ..

theorem static_inv (d : Rib p q) : d.inv.Static U := by
  refine .of_forall fun i _ k l e => ?_
  apply Mat.cols_ne
  rintro rfl
  exact e ((d.val i).degree l).symm

theorem guarded_braid (h : G.Good U) (p q) :
    (braid p q).Guarded G U := by
  filter_upwards [h] with i c k using c.braid ..

theorem guarded_assoc (h : G.Good U) (p q r) :
    (assoc p q r).Guarded G U := by
  filter_upwards [h] with i c k using c.assoc ..

theorem guarded_left (h : G.Good U) (p) :
    (left p).Guarded G U := by
  filter_upwards [h] with i c k using c.left ..

theorem guarded_right (h : G.Good U) (p) :
    (right p).Guarded G U := by
  filter_upwards [h] with i c k using c.right ..

end Rib

theorem Guard.OK.wr (h : G.Good U) {f : MX M p q} (a : G.OK U f) (r) :
    G.OK U (f.wr r) := by
  rw [← MX.seq_id (f.wr r), ← Rib.hom_inv (Rib.braid q r),
    ← MX.assoc, ← Rib.braid_left]
  exact ((Rib.guarded_braid h p r).hom h).seq h (a.wl h r)
    |>.seq h ((Rib.guarded_braid h q r).inv h)

theorem Program.Go.guard {D ι : Type} [AddCommGroup D] {P : Program M U D ι} {b p q f}
    (h : P.Go b p q f) (good : G.Good U)
    (inv : ∀ {b p q f}, P.inv b p q f → G.OK U f) :
    G.OK U f := by
  induction h with
  | invited h => exact inv h
  | soft _ ih => exact ih
  | id => exact good.id _
  | zero h => exact (Guard.OK.zero good).congr h.symm
  | add _ _ a b => exact a.add good b
  | smul _ _ a => exact a.smul good _
  | seq _ _ _ a b => exact a.seq good b
  | wl _ _ _ _ a => exact a.wl good _

theorem Guard.coherent_any : (Guard.any M).Coherent i := by
  constructor <;> intros <;> first | exact True.intro | exact ⟨True.intro,True.intro⟩

theorem Guard.ok_any (f : MX M p q) : (Guard.any M).OK U f :=
  .of_forall fun _ _ _ _ => True.intro

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
