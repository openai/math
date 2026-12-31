module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.VitrineRank
public import OAI.NumberTheory.Langlands.VitrineSpin
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Console on the full cabinet

Extends yearly-viewer interpretation to **all** passive
objects, with slots between any such objects.
Linked to bench: on its wires the same slot
presentation of arrows (tensor iso adjustment).
Its realization on those wires is literally the
restriction along the contraction `d.lens`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

open scoped Ac
open LatticeModifications

open WireSys

@[implicit_reducible] def crystal (C : Ac.{0})
    [Abel C] [Tensor C] [Measured C] [TensorMeasured C] :
    Porthole (AF.id C) where
  ten := (ofCategory C).ten
  W := 1
  pos := one_pos
  unit := len_tUnit _
  sz x Y := ((ofCategory C).len_cyl Y x).trans (congrArg (_ * ·)
    (((len _).sb_top _).trans (div_one _).symm))

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {B : ChartBook Ω}
    {S : WireSys K} {M : PackOn B K} (d : RankDress S M)

abbrev jewelPack := M.after d.m.wire

abbrev cabinet :
    (crystal d.m.cat).sys.Amplifier d.jewelPack d.console.w.port.sys :=
  d.console.amp.pre
    { toHom := .id _
      app_cyl := fun _ _ _ => rfl
      rk_app := fun _ => (div_one _).symm }

theorem cabinet_full : d.cabinet.Full := fun _ y => d.console.full y

theorem cabinet_dances : d.cabinet.Dances (.id Ω) d.console.w.ctrl.storage :=
  d.console.dances.pre _

variable {X Y : d.m.cat} (i : B.Chart)

def caseIso
    (e : IsoA (d.jewelPack.bat i ⊗ₒ X) (d.jewelPack.bat i ⊗ₒ Y)) :
    IsoA (d.console.w.F X) (d.console.w.F Y) where
  hom := d.cabinet.spin i e.hom
  inv := d.cabinet.spin i e.inv
  hom_inv := by rw [← d.cabinet.spin_seq, e.hom_inv]; exact d.cabinet.spin_aid i
  inv_hom := by rw [← d.cabinet.spin_seq, e.inv_hom]; exact d.cabinet.spin_aid i

theorem case_support (f : Mor (d.jewelPack.bat i ⊗ₒ X) (d.jewelPack.bat i ⊗ₒ Y)) :
    d.console.w.stored.Supports (B.loc i) (d.cabinet.spin i f) := by
  rw [← d.console.w.ctrl.supports_graph_iff,d.cabinet.graph_spin]
  exact d.cabinet_dances.support i _

theorem case_passive (f : Mor X Y) :
    d.cabinet.spin i (d.jewelPack.bat i ◁ₐ f) = d.console.w.F.map f :=
  (d.cabinet.socket i).map_map f

variable [Reamp.{0}]

theorem lens_spin {X Y : d.armor.B.N}
    (f : Mor (d.lens (d.pack.bat i ⊗ₒ X)) (d.lens (d.pack.bat i ⊗ₒ Y))) :
    d.glass.amp.spin i f =
      d.cabinet.spin i
        ((d.lens.mul ..).hom ≫ₐ f ≫ₐ (d.lens.mul ..).inv) := by
  let b := d.pack.bat i
  let a : AT ((tLeft b).seq d.lens.toAF) (d.lens.toAF.seq (tLeft (d.lens b))) :=
    { app := fun X => (d.lens.mul b X).inv
      natural := fun {X Y} u => by
        change d.lens.map (aid b ⊗ₐ u) ≫ₐ _ =
          _ ≫ₐ aid (d.lens b) ⊗ₐ d.lens.map u
        apply (d.lens.mul b X).hom_isIso.cancel_left.mp
        rw [IsoA.hom_inv_seq, ← Mor.seq_assoc, ← d.lens.mul_nat_left, Mor.seq_assoc,
          IsoA.hom_inv, Mor.seq_aid] }
  let g := (d.lens.mul b X).hom ≫ₐ f ≫ₐ (d.lens.mul b Y).inv
  have eq := a.graphSb_eq f g (d.lens.mul b X).inv_epic ((d.lens.mul b X).inv_hom_seq _)
  apply (d.lens.toAF.seq d.console.w.F).graphSb_inj.mp
  refine (d.glass.amp.graph_spin ..).trans ?_
  refine (d.ream_close ..).trans ?_
  refine Eq.trans ?_ ((d.cabinet.socket i).hom.wireSb_graph_seq d.lens.toAF g)
  exact congrArg (d.console.amp.close i) eq

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
