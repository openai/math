module

public import OAI.NumberTheory.Langlands.Peat
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt

/-! Lamp damage at a positive aperture. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac
open LatticeModifications PIT

namespace LatticeModifications.Bench.Eye

def scald {B : Bench} {H : Heart} (p : B.Eye H) {X Y} (f : B.Arr X Y) :=
  len H.C (p.map f).ker.obj + len H.C (p.map f).range.quot

variable {B : Bench} {H : Heart} (p : B.Eye H) {X Y : B.N} (f : B.Arr X Y)

lemma scald_nonneg : 0 ≤ p.scald f :=
  add_nonneg ((len _).nonneg _) ((len _).nonneg _)

lemma scald_eq (h : p.scale = 1) :
    p.scald f = 2 * (len _).sb (p.map f).ker + (B.rank Y - B.rank X) := by
  have x : (len _).sb (p.map f).ker + (len _).rk (p.map f) = B.rank X :=
    ((len _).ker_add_rk _).trans ((p.len_eval X).trans (by rw [h,one_mul]))
  have y : (len _).rk (p.map f) + len _ (p.map f).range.quot = B.rank Y :=
    ((len _).sb_add_quot _).trans ((p.len_eval Y).trans (by rw [h,one_mul]))
  rw [← x, ← y]
  unfold scald Length.sb
  ring

end LatticeModifications.Bench.Eye

lemma Cloud.scald_antitone
    [Wires.ExtensionKit.{0,0}]
    (A : Cloud) [QLinear A.C] [A.Central]
    {X Y} (f : A.armor.B.Arr X Y) :
    Antitone (fun e : {x : ℝ // 0 < x} => (A.armor.eye e).scald f) := by
  intro d e le
  dsimp only
  rw [(A.armor.eye _).scald_eq f (A.armor.scale _),(A.armor.eye _).scald_eq f (A.armor.scale _)]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _
  let X₀ := A.R.stored.orig X
  let Y₀ := A.R.stored.orig Y
  let g (w : {x : ℝ // 0 < x}) : Mor (A.W.aperture w X₀) (A.W.aperture w Y₀) :=
    (A.armor.eye w).map f
  change rk (g e).ker ≤ rk (g d).ker
  rw [Cloud.aperture_rk,Cloud.spread_ker,Cloud.aperture_rk,Cloud.spread_ker]
  exact @Wires.coeff_ker_div A.N A.C _ _ _ A.W X₀ Y₀ d e f d.property le

namespace LatticeModifications.Place.Issuer

open Supply
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
variable {d : Podium B}
variable (t : Issuer d) (s : g.Shop)
variable (r : (t.script S).Record)

/-- A single year machine to refer to PIT fees. -/
abbrev millstone : Machine Unit where
  bench _ := d.armor.B
  R _ := (t.costume s).gear r

abbrev Voucher := PIT.Slip (t.millstone s r) ()

def steam (v : t.Voucher s r) (Y : Tokens) (w : {x : ℝ // 0 < x}) :=
  (d.armor.eye w).scald (v.map Y)

lemma steam_anti (v : t.Voucher s r) (Y : Tokens) : Antitone (t.steam s r v Y) :=
  letI := d.minusQ
  d.A.op.scald_antitone _

end LatticeModifications.Place.Issuer

end OAI.NumberTheory.Langlands
