module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Frosting
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Voucher.VoucherProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Avalanche
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Local
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk

/-!
# Proof of the pricing policy

For qualification, Avalanche allows restriction; and
Nativity gets the credential right at one's own vertex
on the X charges.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

namespace Frosting

open ArithmeticIntersections Arith Supply Solo DG Emission Pair Illum
open Exchange Glacier _root_.CategoryTheory Cryos

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S} {r : Wall.Reservoir} {D : Daylight S}
  {I : Type} {U : UFrame I} {H : Station W U}
  {c : Seal.Mode} {A B : Face}

omit [VelocityKit] in
lemma of_descends {P : Pulp W} {i j : P.SeatPad U}
    {g : (P.chapel A i c).C ⟶ (P.chapel B j c).C}
    (d : P.Descends c A B i j g)
    (prices : PricesBack (P.chapel A i c) (P.chapel B j c) g)
    (back : ∀ n (ψ : (P.chapel B j c).C.triCat → ℝ), IsCharge ψ →
      Thrift (P.chapel A i c).P n (g.pull ψ) → Thrift (P.chapel B j c).P n ψ) :
    Winter P.snowLight c P.ask A B P.face i j g where
  pricesBack := prices
  thrift h := ⟨back _ _ h, d.thrift⟩
  gale _ h := d.gale h
  frozen _ h := ⟨d.bora h.1, h.2⟩

variable {cn : Census}

lemma entry (u : Voucher W r D cn) (v : Vista W r D) (a : Avalanche W cn)
    (vase : Vase W r D) {C} (h : H.Serves D r C) (up : c.up)
    (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B) :
    Winter H.star c H.p.ask A B H.P.face H.i H.i (H.petalEntry c A B) := by
  obtain ⟨_, _, _, k⟩ := u.brief h.toSite s
  exact of_descends (a.enter c k t h.ci h.attained (h.fits (Vista.sub s)))
    (v.pricesBack vase h up s t)
    fun _ _ q => v.thrift vase h up s t q.iso

variable [W.Installed] [Solo.Desk W] [Theme.GrowLaw] [BareLaw]

lemma walk (u : Voucher W r D cn) (n : Nativity W) (a : Avalanche W cn)
    (h : H.Site D r) (c : Seal.Mode)
    (s : B = H.F ∨ B = H.G) {i : H.p.SeatPad U}
    (fit : (H.p.patch I).Fits ⊤ B H.P.face i) (eq : i.tempo = H.i.tempo) :
    Winter H.star c H.p.ask B B H.P.face i H.i (H.pricingWalk c B i) ∧
    ∀ z ∈ B.cone.tube, (H.pricingWalk c B i).Shows
      ((SavedVenue H.star c B i).P.price z) ((H.petalVenue c B).P.price z) 1 := by
  have last := h.fits (Vista.sub s)
  obtain ⟨_, _, _, k⟩ := u.brief h s
  have g := Voucher.ground k U
  have l := (bareLaw W.bg.N.op c).toBasicLaw
  have tr := g.tracks l
  have sh : ∀ z ∈ B.cone.tube, (H.p.snowWalk c B i H.i).Shows
      ((H.p.chapel B i c).P.price z) ((H.p.chapel B H.i c).P.price z) 1 := by
    obtain ⟨_, b⟩ := n.bench (c := c) h.viable h.attained h.ci k.ne fit
    obtain ⟨_, b'⟩ := n.bench (c := c) h.viable h.attained h.ci k.ne last
    intro z hz
    exact (g.passport l fit last eq.le).shows b b' hz (.self hz)
  refine ⟨of_descends (a.walk c h.viable k.ne h.ci h.attained fit last eq.le) ?_ ?_, sh⟩
  · refine ⟨tr.iso fit last eq, ?_⟩
    intro _ z hz
    exact ⟨z, hz, display_back (sh z hz)⟩
  · intro n ψ q t
    let f := H.p.snowWalk c B i H.i
    let b := H.p.snowWalk c B H.i i
    have bf : b ≫ f = 𝟙 _ := (tr.comp last fit last eq.ge eq.le).trans (tr.id last)
    have e : b.pull (f.pull ψ) = ψ := by rw [← q.pull_comp, bf]; exact q.pull_id
    rw [← e]
    exact (a.walk c h.viable k.ne h.ci h.attained last fit eq.ge).thrift t

theorem prove (u : Voucher W r D cn) (v : Vista W r D)
    (m : LocalMarket W r D) (n : Nativity W) (a : Avalanche W cn)
    [TimeLaw] : Frosting W r D where
  issues vase _ _ H _ h c up := {
    entry s t := entry u v a vase h up s t
    walk s _ t eq := (walk u n a h.toSite c s t eq).1
    walk_shows s _ t eq z := (walk u n a h.toSite c s t eq).2 z
    award x _ _ _ l k := n.returns (c := c) h.viable h.attained h.ci H.nonemptyX h.fitsX
      (.inl (m.laud h.toSite l k)) x.finder x.mount
    counts _ _ k := a.counts (P := H.p) (i := H.i) k.1
    ofGale x _ hc k := by
      intro z hz _ _ _ _ _ _ fit
      obtain ⟨_, _, f⟩ := (k.chill hc x.finder).frost hz
      exact ⟨_, f.quotes x.mount x.isOpen x.lens fit⟩ }

end Frosting
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
