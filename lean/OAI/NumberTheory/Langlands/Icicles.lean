module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Catch
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter

/-! On plain cells upper cuts are top, so even before knowing signed
rank match and literal thinness we get plain rank match. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer

open scoped Ac
open Dust Supply

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
variable {d : Podium B}
variable (t : Issuer d) {s : g.Shop}
variable {r : (t.script S).Record} {T : Tray}

lemma peat_top (char : d.Charter s) (ok : r.Sound)
    (e : r.tray = T) (w) {c : Cell Badge} (fit : c.Fits T.badges) (plain : c.G = ∅) :
    t.peat s r w c e = ⊤ := by
  subst T
  have v := (char.key t).shiny.valid r ok
  let g := t.chart s r
  let R : AF (t.costume s).a.B.N _ := (d.armor.eye w).eval
  have ip : g.weave.retract c ≫ₐ g.weave.inc c = aid _ := by
    cases c; cases plain
    exact v.signed.plain fit.sub
  have epi : (R.map (g.weave.inc c)).Epic := by
    have sec : R.map (g.weave.retract c) ≫ₐ R.map (g.weave.inc c) = aid _ := by
      rw [← R.map_seq,ip,R.map_aid]
    exact Mor.epic_iff.mpr fun x => ⟨R.map (g.weave.retract c) x,
      by rw [← Mor.seq_apply,sec,Mor.aid_apply]⟩
  change g.coal R c = ⊤
  rw [Chart.coal,epi.range]
  exact Mor.pull_top _

end OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


open Flares Yard Lander
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
variable (R : t.DayRights s l y H)


variable {w : I → ℝ} (W : Covers x d w)
variable (h : x.Status t f d r) (k : x.PageOK m e d n)
variable (P : Tug m) (o : x.Orbit)
open Dust

lemma neg_top (i) {c : Cell Badge} (fit : c.Fits (d.tray i).badges) (plain : c.G = ∅) :
    negativeTop R W h e o i c = ⊤ := by
  unfold negativeTop
  rw [(t.issuer _).peat_top (t.charter _ R.mood.charter) (h.sound _) _ _ fit plain]
  exact RankMono.map_top _

include P

set_option backward.isDefEq.respectTransparency.types false in
lemma pos_top (i) {c : Cell Badge} (fit : c.Fits (d.tray i).badges) (plain : c.G = ∅) :
    positiveTop R W h k i c = ⊤ := by
  let X := ((g.mill (d.tray i)).cell c).col
  have a := P.pull x.cabin (W.height i) (X := X) (Y := X) 0 (fun _ => ⊤)
  simp only [AF.map_zero,Mor.zero_pull] at a
  unfold positiveTop
  refine Eq.trans (congrArg _ (funext fun j => ?_)) a.symm
  exact (m.issuer R.mood.polished).peat_top R.mood.charter (k.sound ⟨i,j⟩) _ _ fit plain

variable {Y : I → Tokens} {μ : I → Marker}

include o h k in
lemma plain_value [SprintKit] (span : ∀ᶠ i in U.f, 1 ≤ x.W i)
    (good : ∀ᶠ i in U.f, Tagged f r Y μ i)
    (plain : ∀ᶠ i in U.f, (Y i).Plain) :
    Tendsto (fun v => (valA R n Y v - valD s r Y v.1) / (r.scale v.1).unit (μ v.1))
      (x.burst U).f (𝓝 0) := by
  have W : Covers x d x.W := ⟨span,fun _ => le_rfl,.inl rfl⟩
  let a := positive R W h k P.packs
  let b := negative R W h e o
  let c := pine d Y
  let net := fun i => (rk ((b i).col (c i)) - rk ((a i).col (c i))) /
    (r.scale i).unit (μ i)
  have outer : Tendsto net U.f (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) (overlap R W h k P.packs o good)
    rw [Real.norm_eq_abs]
    have pos := (r.scale i).unit_pos (μ i)
    unfold net denom
    rw [abs_div,abs_of_pos pos,mul_comm _ (x.W i),mul_div_mul_left _ _ (W.pos i).ne']
    exact div_le_div_of_nonneg_right
      ((abs_rk_sub_le_rdist ..).trans (le_add_of_nonneg_right dist_nonneg)) pos.le
  refine (tendsto_rows ?_).mp outer
  filter_upwards [good,plain] with i gi pi
  obtain ⟨_,gi⟩ := gi
  rw [h.tray] at gi
  have fit : (c i).Fits (d.tray i).badges := (h.valid.tray_names _).fits gi.valid
  have pd : (c i).G = ∅ := pi.dust _
  have eq :
      rk ((b i).col (c i)) - rk ((a i).col (c i)) =
        gap (positiveTop R W h k i (c i)) ((a i).col (c i)) - valD s r Y i := by
    unfold valD
    rw [h.tray]
    change _ = _ - _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer.value _ _ _ (c i)
    erw [← (negative_cost R W h (e := e) o i fit).2.2,neg_top R W h o i fit pd,
      pos_top R W h k P i fit pd,gap,gap,top_inf_eq,top_inf_eq,sub_sub_sub_cancel_left]
    rfl
  unfold net
  rw [eq]
  refine (((positive_cost R W h k P i fit).2.1.sub_const _).div_const _).congr fun j => ?_
  unfold valA
  rw [h.tray_ep k,h.tray]

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
