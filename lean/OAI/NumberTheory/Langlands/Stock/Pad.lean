module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.WireSys.Spectate
public import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.MapWire

/-!
# Contracting a spectator in a reserved pad

An isomorphism between unit and spectator gives an operation-preserving
embedding. When it lives in a pad disjoint from an old predicate, this
contraction inverts broadcast on that predicate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Stock
open scoped Ac

variable {B : Ac.{0}} [Tensor B] {T : Store.{0}}

structure Pad (Q : Stock B T) (d : T.Region) (R : B) where
  iso : IsoA (Q.F R) (Q.F (tUnit B))
  here : Q.stored.Supports d iso.hom

variable {d : T.Region} {R X Y : B}

theorem exists_pad (Q : Stock B T) [Q.Sound] (hd : T.Bank d)
    (r : Q.sys.mass R = 1) : Nonempty (Pad Q d R) := by
  rw [Q.port.mass_eq] at r
  obtain ⟨e⟩ := Sound.rich (W := Q) (X := Q.F R) (Y := Q.F (tUnit B))
    (by rw [Q.len_eq,Q.len_eq]; exact r.trans Q.port.rank_unit.symm)
  obtain ⟨u,h⟩ := Q.stored.exists_iso hd e
  exact ⟨u,h⟩

namespace Pad

open CategoryTheory.Langlands

variable {Q : Stock B T} (p : Pad Q d R)

/-- Collapse the spectator. -/
def rho (X) : IsoA (Q.F (R ⊗ₒ X)) (Q.F X) :=
  (Q.A.wrIso p.iso X).trans (Q.F.iso (tLUnit X))

theorem here_rho (X) : Q.stored.Supports d (p.rho X).hom :=
  (p.here.wr X).seq (Q.stored.supports_passive ..)

theorem rho_hom (X) :
    (p.rho X).hom = Q.A.wr p.iso.hom X ≫ₐ Q.F.map (tLUnit _).hom := rfl

theorem nat (f : Mor X Y) :
    Q.F.map (R ◁ₐ f) ≫ₐ (p.rho Y).hom = (p.rho X).hom ≫ₐ Q.F.map f := by
  rw [rho_hom,rho_hom,← Mor.seq_assoc,← Q.A.wr_natural,
      Mor.seq_assoc,Mor.seq_assoc,← Q.F.map_seq,tLUnit_nat,Q.F.map_seq]

theorem assoc (X Y) :
    Q.F.map (tAssoc _ _ _).hom ≫ₐ (p.rho (X ⊗ₒ Y)).hom = Q.A.wr (p.rho X).hom Y := by
  rw [rho_hom,rho_hom,← Mor.seq_assoc,← Q.A.wr_assoc,Mor.seq_assoc,
    ← Q.F.map_seq,tAssoc_tLUnit,Q.A.wr_seq,Q.A.wr_passive]

theorem square_pull {C : Ac} [Abel C] {W X Y Z : C}
    (e : IsoA W Y) (d : IsoA X Z) {f : Mor W X} {g : Mor Y Z}
    (h : f ≫ₐ d.hom = e.hom ≫ₐ g) (s : Sb X) :
    e.hom.push (f.pull s) = g.pull (d.hom.push s) := by
  have t : e.inv ≫ₐ f = g ≫ₐ d.inv := by
    rw [← Mor.seq_aid (e.inv ≫ₐ f), ← d.hom_inv,
      Mor.seq_assoc, ← Mor.seq_assoc f, h, Mor.seq_assoc, IsoA.inv_hom_seq]
  rw [e.push_eq_pull,d.push_eq_pull,← Mor.seq_pull,t,Mor.seq_pull]

variable (m : Q.sys.mass R = 1)

def contract : (Q.sys.spectate R m).Emb Q.sys where
  app {X} s := (p.rho X).hom.push s
  app_top {X} := (p.rho X).sub.map_top
  app_bot := Mor.push_bot _
  app_inf {X} := (p.rho X).hom_monic.push_inf
  app_sup := Mor.push_sup _
  app_map {X Y} f s := by
    change (p.rho Y).hom.push ((Q.F.map (R ◁ₐ f)).push s) = _
    rw [← Mor.seq_push,nat,Mor.seq_push]
    rfl
  app_pre f := square_pull _ _ (p.nat f)
  app_cyl Y X s := by
    change (p.rho (X ⊗ₒ Y)).hom.push
      ((Q.F.map (tAssoc ..).hom).push (Q.port.ten.cylSb Y s)) = _
    rw [← Mor.seq_push,assoc]
    exact (Q.port.ten.cyl_push _ Y _).symm
  rk_app {X} s := congrArg (· / Q.port.W)
    ((len Q.C).sb_push_monic (p.rho X).hom_monic s)

theorem move {n} (h : T.Agree d n 1) (s : Q.sys.pred (R ⊗ₒ X)) :
    Q.ctrl.run n (p.contract m s) = p.contract m (Q.ctrl.run n s) := by
  trans (Q.stored.move n (p.rho X).hom).push (Q.ctrl.run n s)
  · exact (Q.ctrl.run n).wireSb_push _ _
  rw [(p.here_rho X).fix h]
  rfl

theorem apart {s : Q.sys.pred X} (h : Q.ctrl.Supports dᶜ s) :
    p.contract m (Q.sys.spectateEmb R m s) = s := by
  have sq : Q.F.map (tBraid X R).hom ≫ₐ (p.rho X).hom =
      Q.A.wl X p.iso.hom ≫ₐ Q.F.map (tRUnit X).hom := by
    rw [rho_hom,← Mor.seq_assoc,← Q.A.wl_braid,Mor.seq_assoc,
      ← Q.F.map_seq,tBraid_tLUnit]
  apply eq_of_le_of_rk_ge
  · change (p.rho X).hom.push
      ((Q.F.map (tBraid X R).hom).push (Q.port.ten.cylSb R s)) ≤ _
    rw [← Mor.seq_push,sq,Mor.seq_push]
    refine (Mor.push_mono _ (Q.ctrl.apart h p.here disjoint_compl_left)).trans_eq ?_
    exact Q.port.ten.cyl_unit s
  · rw [(p.contract m).rk_app,(Q.sys.spectateEmb R m).rk_app]

end Pad
end OAI.NumberTheory.Langlands.Stock
