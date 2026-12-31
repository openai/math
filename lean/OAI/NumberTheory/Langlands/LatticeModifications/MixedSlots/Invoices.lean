module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Trial.Drawers
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Pictures
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drawer.Invoices

/-!
# Direct formulas on arithmetic envelopes in mixed pressure

As in `PressureRoots.Resolve`. `False` parameter to `Absolute`: no saturation claim here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open ArithmeticIntersections Arith Wall
open scoped Flume

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] {f : Festival B T R} {a : Trial w} {t : w.Tree} {τ : a.Times}

namespace Trial

lemma mean_small (ok : Rectifies w f) (h : a.Lengthy τ) :
    (a.globalDrawer f t τ).Small a.U.f :=
  (ok a t τ h).mono fun _ hi => hi.1

lemma eval_small [Complete B.R] (ok : Rectifies w f) (h : a.Lengthy τ) (e) :
    (a.evalDrawer f t τ e).Small a.U.f := by
  filter_upwards [mean_small (t := t) ok h] with i hi x
  have b := (B.prime p).allBounded (a.rect_bound f t τ i x)
  change (B.prime p).sections.rep (a.rect f t τ i x) (e i) ≤ 0
  rw [← (B.prime p).sections.rep_zero_exact _ (e i)]
  exact b.le (LMS.Sections.good_zero ..) (hi x) _

end Trial

variable [Flume]
variable {d : Stamp w} {H : d.Header} (X : d.Rig) (hx : H.On X.cell)

local notation "assay" => a.assay f t τ
local notation "uf" => a.U.f
local notation "col" => d.column H X hx d.book

namespace Register

variable {m : Threshold}
    (ok : Rectifies w f) (reg : Register w f m) (h : a.Lengthy τ)
    (header : d.CanPrint H guild (w.floor m))
include reg h header

private lemma result {L : a.I → Type*} [∀ i, Lattice (L i)]
    [∀ i, Ranked (L i)] [∀ i, BT (L i)]
    {D : Drawer a.Pose L} {r} (hr : D.Records assay r) (sd : D.Small uf) :
    (∀ c, D.Tail assay uf ((col).upstairs c) (d.costs X a)) ∧
    D.Absolute assay uf (∑ i, (col).mass 0 i) False := by
  have := a.ci
  have laws := reg.pressure a t τ h
  have pages := laws.printed d H header X hx
  have rc := Drawer.receipt hr laws.sound
  rw [← pages.degree]
  refine ⟨fun c => rc.tail sd pages.honest ?_ (pages.forecast _ c),
    rc.absolute sd (laws.absolute r) False.elim⟩
  intro g
  obtain ⟨k,hk⟩ := pages.bounded g
  exact ⟨k,fun _ => (le_abs_self _).trans (hk _ _)⟩

include ok

theorem mean_result :
    (∀ c, (a.globalDrawer f t τ).Tail assay uf ((col).upstairs c) (d.costs X a)) ∧
    (a.globalDrawer f t τ).Absolute assay uf (∑ i, (col).mass 0 i) False :=
  result X hx reg h header (a.global_records f t τ) (Trial.mean_small ok h)

theorem eval_result [Complete B.R] (e) :
    (∀ c, (a.evalDrawer f t τ e).Tail assay uf ((col).upstairs c) (d.costs X a)) ∧
    (a.evalDrawer f t τ e).Absolute assay uf (∑ i, (col).mass 0 i) False :=
  result X hx reg h header (a.eval_records f t τ e) (Trial.eval_small ok h e)

end Register
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
