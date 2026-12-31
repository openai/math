module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Ski
public import OAI.NumberTheory.Langlands.LatticeModifications.Loggia
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Cyclones
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical

/-!
From Solarium to Ski, via Balm for point settlements and Cyclones for Gales.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open ArithmeticIntersections

open KH Supply _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {D : Daylight S}

lemma morn {p : Nat.Primes} {l : S.Scope p}
    {I : Type} {U : UFrame I} {y} {T : I → Terrain l y} {t : Terrain l y}
    {f j A z q b} {φ : Fleck (fun i => (T i).venue) j}
    (cl : Terrain.Climate U f T t) (on : Terrain.On U f A z)
    (mild : ∀ c ∈ A, c.exp < 1)
    (live : XP.Live f q A.width b) (bp : 0 < b) (m : Morning D U T f φ q) :
    ∃ r, ↑b < r ∧ D.Morn U T t z A φ r := by
  obtain ⟨-,sl,ord,native,x,K,R,light,compact,colors,pos,w,lt⟩ := m
  have slots := slots_badges on live bp sl
  have qtypos : 0 < qty A :=
    Finset.sum_pos (fun c _ => Rat.cast_pos.mpr c.pos) (nonempty_badges live bp)
  refine ⟨D.aperture x K R A, (qty_bound on live).trans_lt
    (mul_lt_mul_of_pos_right lt qtypos), cl.mono on.face, on.flight,ord,slots,
    mild,native,x,K,R,light,compact,?_,pos,w,le_rfl⟩
  intro c hc
  exact compact.1.isClosed.mem_of_tendsto (cl.colors _ (on.col hc))
    (colors.mono fun _ h => h _ (on.col hc))

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

lemma treaty_balm {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
    {good : ∀ o : Outpost B, S.Scope o.p → Prop}
    (tr : Notary.Treaty D good) (g : good o l) : Balm o l D := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ fits cl on mild live p m
  obtain ⟨r,lt,h⟩ := morn cl on mild live p m
  obtain ⟨v,z⟩ := tr.settles g (fits.mono on.face) h
  exact ⟨v,r,lt,z⟩

variable [Arith.HaveSun] [Wires.ExtensionKit.{0,0}]
  {W : Atrium S} [W.Physical] {c : Census}
  {o : Outpost W.bg} {l : S.Scope o.p} {H : Legend.Patch l}

theorem ski (sol : W.Solarium c D) (g : W.good o l)
    (p : o.Patrician H) (cy : (W.fleet o.p).Cyclones.{0} l) :
    Ski o D H where
  balm := treaty_balm sol.treaty g
  patrician := p
  bright := sol.bright g
  prism w := sol.prismatic g
  gales w v := by
    have has : (W.fleet o.p).has o.vox := by
      obtain ⟨-,act⟩ := g
      cases act with
      | mk _ _ => exact (W.member _ _).has
    exact cy _ (fun _ => o.vox) (fun _ => has) _ _ v _

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
