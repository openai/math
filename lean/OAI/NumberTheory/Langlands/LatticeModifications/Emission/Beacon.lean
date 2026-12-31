module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.TotalFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Admits.Projection

/-!
# Yoke for matched rigs

Take the two rolls resulting from the synchronized rigs and postcompose
with the comparison to the combined step. They are then matched
on all core seeds (at common live positions), precisely for
the signal of the projector.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open _root_.CategoryTheory PIT

@[instance_reducible]
def showAF {A B : Ac} (F : AF A B) : A ⥤ B where
  obj := F.obj
  map := F.map
  map_id := F.map_aid
  map_comp := F.map_seq

@[instance_reducible]
def showIso {A : Ac} {X Y : A} (e : IsoA X Y) : X ≅ Y :=
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

theorem isIso_cat {A : Ac} {X Y : A} {f : Mor X Y} (h : f.IsIso) : IsIso f.cat := ⟨h⟩

namespace Projector.Splice

open _root_.CategoryTheory PIT Filter DG

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable (P : Projector x y b)
variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {T : Type} [SmallCategory T] {r : Rig x eff T} {s : Rig y eff T}

variable {P}
variable (m : P.Splice r s) (a : P.Admits)
variable (h : P.Plugged) (ok : r.Fits)

local notation "sig" => a.signal eff
local notation "lr" =>
  (Roll.pre (r.roll.post (showAF h.flash.left)) (x.take eff))
local notation "rr" =>
  (Roll.pre (s.roll.post (showAF (Flash.right b y.H))) (y.take eff))

def iso (c : (x.core.seeds eff).Obj) (t : T) (hc : (lr).live c t) :
    (lr).obj c t ≅ (rr).obj ((sig).v c) t :=
  showIso (((m.strip c.1.val t).place h).total (ok ((x.take eff).obj c) t hc))

theorem natural (c : (x.core.seeds eff).Obj) {t t' : T} (f : t ⟶ t')
    (hc : (lr).live c t) (hc' : (lr).live c t') :
    (lr).map c f ≫ (m.iso a h ok c t' hc').hom =
      (m.iso a h ok c t hc).hom ≫ (rr).map ((sig).v c) f :=
  ((m.strip_trades c.1.val f).rel h).total (ok ((x.take eff).obj c) t hc) (ok ((x.take eff).obj c) t' hc')

theorem fraction {c d} (e : (x.core.seeds eff).edge c d) (p : (sig).paths e)
    (t : T) (hc : (lr).live c t) (hd : (lr).live d t) :
    IsIso ((sig).pin rr e p t) ∧
      (sig).pin rr e p t ≫ (m.iso a h ok c t hc).inv ≫ (lr).stroke e t ≫
          (m.iso a h ok d t hd).hom = (rr).stroke ((sig).num e p) t := by
  cases e with
  | @horizontal c d f k =>
      change P.Sale (c := c.val) (d := d.val) f at p
      obtain ⟨hi,he⟩ := ((m.strip_tolls p t).sail h).total (ok ((x.take eff).obj (c,k)) t hc) (ok ((x.take eff).obj (d,k)) t hd)
      exact ⟨isIso_cat hi,he⟩
  | @vertical c k l z =>
      constructor
      · change IsIso (𝟙 ((rr).obj ((sig).v _) t))
        infer_instance
      rw [← cancel_epi (m.iso a h ok _ _ hc).hom]
      have e : (sig).pin rr (.vertical c z) p t = 𝟙 _ := rfl
      rw [e, Category.id_comp, Iso.hom_inv_id_assoc]
      exact ((m.strip_id c.val t).rel h).total
        (ok ((x.take eff).obj (c,k)) t hc) (ok ((x.take eff).obj (c,l)) t hd)

/-- Match of the two rolls -/
def yoke : (sig).Yoke lr rr where
  iso c t hc _ := m.iso a h ok c t hc
  natural c _ _ f hc _ hd _ := m.natural a h ok c f hc hd
  isIso e p t hc _ hd _ := (m.fraction a h ok e p t hc hd).1
  commute e p t hc _ hd _ := (m.fraction a h ok e p t hc hd).2

end Projector.Splice
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
