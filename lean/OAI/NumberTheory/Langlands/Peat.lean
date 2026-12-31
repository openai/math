module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer.Scroll
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Coals
public import OAI.NumberTheory.Langlands.Wires.RiseKer

/-! Literal excess on a literal cell at positive aperture. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Cloud

variable [Wires.ExtensionKit.{0,0}] (A : Cloud) [A.Central] {s t : {x : ℝ // 0 < x}}

lemma aperture_ker_antitone (h : s ≤ t)
    {X Y : A.N} (f : Mor X Y) :
    rk ((A.W.aperture t).map f).ker ≤ rk ((A.W.aperture s).map f).ker := by
  rw [aperture_rk,spread_ker,aperture_rk,spread_ker]
  have r := @Wires.coeff_ker_div A.N A.C _ _ _ A.W X Y s t (A.W.wire.map f) s.property h
  rw [A.W.coeff_wire,A.W.coeff_wire] at r
  exact r

end OAI.NumberTheory.Langlands.Cloud

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer

open scoped WindowOp Ac
open Supply Dust

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
variable {d : Podium B}
variable (t : Issuer d) (s : g.Shop)
variable (r : (t.script S).Record)
variable {T : Tray}

variable (w : {x : ℝ // 0 < x}) (c : Cell Badge)

abbrev value :=
  d.armor.B.rank ((t.chart s r).signed c).v

abbrev cinders :=
  rk ((d.armor.eye w).eval.map ((t.chart s r).mill.cell c).d).ker

def ash := t.cinders s r w c - t.value s r c

lemma ash_antitone : Antitone (fun w => t.ash s r w c) :=
  fun _ _ h => sub_le_sub (d.A.op.center.aperture_ker_antitone h _) le_rfl

abbrev peat (e : r.tray = T) :=
  (t.scroll s r e).coal ((d.armor.eye w).eval) c

variable {s r c}
variable (char : d.Charter s) (ok : r.Sound) (e : r.tray = T)
include char ok

theorem burn (fit : c.Fits T.badges) :
    let l := t.photograph s r w e
    l.col c ≤ t.peat s r w c e ∧
      t.peat s r w c e ≤ l.pit c ∧
      gap (t.peat s r w c e) (l.col c) = t.value s r c ∧
      gap (l.pit c) (t.peat s r w c e) = t.ash s r w c := by
  subst T
  let p := d.armor.port w
  let g := t.chart s r
  have valid := (char.key t).shiny.valid r ok
  have sz : len _ ((d.armor.eye w).eval (g.signed c).v) = t.value s r c := by
    refine ((d.armor.socket w).eye.len_view _).trans ?_
    rw [d.armor.scale,one_mul]
  refine ⟨g.col_le p c, g.coal_le_pit p valid fit,
    Eq.trans ?_ ((g.coal_rk p valid fit).trans sz),
    (g.pit_gap p valid fit).trans (congrArg (_ - ·) sz)⟩
  rw [gap, inf_eq_right.mpr (show (t.photograph s r w rfl).col c ≤ t.peat s r w c rfl from g.col_le p c)]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer
