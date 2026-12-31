module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Spread.Dealer
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Spread.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Projection

/-! Acting torch gives actual price terms. Net cannot cancel the claim: the Pie blocks each test through the antenna lamp. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open _root_.Filter _root_.Topology Wall Supply MGL
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [GenericKit.{0}] [VelocityKit.{0}]
    {B : Backdrop} {hub : Supply.Col} {f : Face} {tune : Tuner}
    {a a' : Antenna S B hub f tune}
    {t : Deck a.s} {R : Record t} {r : Treaty R} {D : Dress}

open Rates

structure Rollcall (a : Antenna S B hub f tune) (x : ℝ) : Prop where
  wired : Wired a.l
  mime (i) (g : Setup B.rates tune S.chassis x) : g.Fits → g.MimeLaw (a.ear i).choir
  ink (k) : Real.log (Nat.card (Ink.label tune (S.Idx k) x)) ≤ x ^ (1.5:ℝ)

omit [VelocityKit] in
private lemma lamp_dawn {i} {c : a.Center i} (on : a.On i c) (hd : a.s.Wears D)
    {g} (mem : g ∈ a.s.blot.mask) :
    Morning a.s i (a.drift i) ((a.lamp c hd g).pair hd.slot) :=
  ⟨on.1,g,mem,a.addr_label ((a.focus c).site false) on.2 g⟩

namespace Spread.Valid
variable {q : Spread r} (v : q.Valid)
include v

omit [VelocityKit] in
private lemma counter {ρ} (pos : 0 < ρ) : Rates.Counter (cap q.v.s) ρ (q.b.ceiling ρ) := by
  have big := v.coins.vault.trans v.coins.ceil
  rw [Buffet.ceiling,mul_assoc]
  exact ⟨pos, (div_le_self pos.le big).trans
      (le_mul_of_one_le_right pos.le v.coins.vault),
    mul_le_mul_of_nonneg_left v.coins.ceil pos.le⟩

variable {i} (P : a.s.Party a.o D)
    {z : r.plate} {w : q.Bot D (a.s.m D i)} (ok : q.Lease P.w z w)
    {c : a.Center i} {N : (q.torch w).Lights f}
    {ρ : ℝ}
include ok

private lemma loss (k) :
    (q.torch w).loss q.v.s k ≤ w.mass k * q.v.s ^ (-1.8:ℝ) :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le v.coins.large_x (by norm_num)) (v.mass_nonneg ok k)

theorem terms [HaveLocale] (law : Rollcall a q.v.s)
    (on : a.On i c) (rise : a.Glows P.w c (q.torch w) q.v.s N)
    (small : ρ ∈ Set.Ioc 0 q.v.u0)
    (bull : q.bulletin ρ i (a.drift i))
    (gl : a.s.r.Glints D.hull i q.v.ε)
    {e} (showing : (P.band i).Shows e)
    (act : ((q.torch w).request q.v.s N).Acts tune c e) :
    Insertion.Terms (P.image i (q.b.ceiling ρ)) 1 (q.b.ceiling ρ)
      (a.s.stock D i).target ((a.s.stock D i).toll ρ)
      (fun x => q.Raw P ρ z ⟨_,x⟩) := by
  let h := (q.torch w).setup q.v.s B tune
  let b := a.ear i
  have mime : h.MimeLaw b.choir := law.mime _ _ (ok.layout.fits ..)
  obtain ⟨plan,W,fits,good⟩ := ok.plan ρ small
  apply showing.terms (w := fun x => (a.s.stock D i).coupon b.vox (a.s.music D i x))
  have ct := counter v small.1
  -- Ascription blocks expected-type propagation through the full optic image.
  refine (rise.fine.heat (x := a.s.music D i) ct (v.good.ceiling small.1).le fits
    (sw := W) ?_ ?_ act : _)
  · intro k j
    change h.Repels b.choir _ _ plan W k
      (h.echo b.choir ((N k).film c j) (some k)) ((N k).loss j)
    obtain ⟨e₁,g,mem,e₂⟩ := rise.lamp k j
    rw [e₁,e₂]
    have inside : Holds (a.lamp c P.w g) := fun chip _ =>
      (law.wired.lie.chartAt_ok (a.s.r.x chip).style).one_mem (Chip.side_pos ..).le
    obtain ⟨light,silent⟩ := Bulletin.first P.w q.v _ _ w law.wired bull gl inside
      (lamp_dawn on P.w mem)
    exact (good _ light.mild _ light.lit).2 silent tune b.choir law.ink mime k _ _
      (ct.upper.trans (mul_comm ..).le) (loss v P ok k)
  · rintro x lo hi ⟨inside,taut,_,_,land,dep,pay⟩
    have light := Bulletin.lands P.w q.v _ _ w law.wired bull gl (x := x) inside land dep
    have help := (good _ light.mild _ light.lit).1
    exact ⟨⟨taut,help.reasonable⟩,help.rehearses tune b.choir pay mime⟩

end Spread.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

