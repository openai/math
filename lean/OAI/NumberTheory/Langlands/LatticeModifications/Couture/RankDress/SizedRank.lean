module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Enamel
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Cabinet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Sized
import OAI.NumberTheory.Langlands.Tether

/-!
# Exact slots on attained rank models
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

open scoped Ac
open LatticeModifications

open WireSys ArithmeticShtukas.Vitrine

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {B : ChartBook Ω}
    {S : WireSys K} {M : PackOn B K} (d : RankDress S M)
    [S.Attained] [Reamp.{0}]

theorem sized : Sized d.glass.amp (d.armor.ctrl ()) :=
  fun i _ x => Amplifier.exact_support d.glass.dances d.glass.full
    (fun _ h => d.empty h) i x

theorem cabinet_empty {X}
    (x : d.console.w.sys.pred X)
    (hx : d.console.w.ctrl.Supports ⊥ x) :
    ∃ y, d.cabinet.base y = x := by
  obtain ⟨Z,Y,i,e,a,b⟩ := d.m.dense X
  let P := d.console.w.sys
  let p := P.map i (P.pre e x)
  have free : d.console.w.ctrl.Supports ⊥ p := by
    intro m n h
    let r := d.console.w.ctrl.run
    change (r m).app _ = (r n).app _
    unfold p
    erw [(r m).app_map,(r n).app_map,(r m).app_pre,(r n).app_pre]
    exact congrArg _ (congrArg _ (hx h))
  obtain ⟨z,hz⟩ := d.empty (X := d.expand Z) (x := p) free
  have hp : d.cabinet.base z = p :=
    ((d.console.amp.pull_spec d.consign).base (X := d.expand Z) _).symm.trans hz
  let Q := (crystal d.m.cat).sys
  refine ⟨Q.map e (Q.pre i z), ?_⟩
  rw [d.cabinet.base.app_map,d.cabinet.base.app_pre,hp]
  have ha := d.console.scales.exact.map_monic a
  have hb := d.console.scales.exact.map_epic b
  exact (congrArg _ (ha.pull_push _)).trans (hb.push_pull _)

theorem cabinet_sized : Sized d.cabinet d.console.w.ctrl :=
  fun i _ x => Amplifier.exact_support d.cabinet_dances d.cabinet_full d.cabinet_empty i x

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
