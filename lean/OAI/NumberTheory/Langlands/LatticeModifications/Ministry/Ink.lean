module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Vetting
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Observe
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.Star
public import OAI.CategoryTheory.Langlands.WindowTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Run
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Warehouse
import OAI.NumberTheory.Langlands.LatticeModifications.Spark.Morning.Square
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance

/-!
# Printing both almanacs

At each qualifying epoch, West/East merge revenue superadditivity
for the two separated packets at posted prices, together with blending,
gives the square condition. We do this for both the province and
raw site almanacs of the spire. Only the almanacs of the spire itself
need this condition, not every possible extension of the unary pricing.
-/

@[expose] public noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter Supply Costume Emission Lander Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}

variable [LocalCore C] [SemTensor C] [TailTensor C]

namespace Still

variable {a : Still x U t} {H : Fleet R p} {Pch : Legend.Patch l}
  {dim : Finset ℕ → ℝ → ℝ}
  {v : s.Stays t.venue} {f g : Face}
  {lit : a.shot.run.Lit} {k : PIT.Dials I}

namespace Engaged
variable (j : a.Engaged H Pch dim e f g)
include j

local notation "Q" => a.floor H v e lit g k
local notation "r" => a.wheel g k

lemma imprint_raw (d) :
    ((Q).raw d).Imprint (wing r s d) (Q).D (Q).c (Q).W :=
  (j.wages.imprint₀ (j.wingNE d) ((g.onSlots_subset _).trans j.sub)
    (show a.shot.Stores H (g.onSlots {s.slot d}).slots ((Q).raw d) from by
      rw [j.wingSlots]
      apply stores)).dial k

omit j [GenericKit] in
private lemma packet {A : Badges} {n : ℕ} (h : A.slots = {n}) : A.Nonempty :=
  Finset.image_nonempty.mp (show A.slots.Nonempty from h ▸ Finset.singleton_nonempty n)

variable [VelocityKit.{0}] [StarTensor C] [WindowTensor C] [Subsingleton (Eval C)]
variable (vo : ∃ v : Vocalist R p C, v.vox = D)
include vo

variable {X : Type*} {b : Bool → Booklet a.shot.h a.shot.b X}
  {loc : Bool → s.q.Pair → X} {dir : Bool → s.Pair → X}

lemma print (eye : a.Eye H v b loc dir)
    (im : ∀ d, (b d).Imprint (wing r s d) (Q).D (Q).c (Q).W)
    (d) : ((Q).almanac b dir d).Print r (Q).D (Q).c := by
  have u : (Q).Basic := j.basic
  have bis := bisects («r» := a.wheel g k) j.eagle.air.sane.diff j.slots d
  refine ⟨u.printing, bis, im d, im _, u.imprint, ?_⟩
  obtain ⟨V, rfl⟩ := vo
  filter_upwards [j.episodes, j.separates] with i epi iso A B Z ha hb hz cat
  have la := ha.slots.trans (j.wingSlots d)
  have lb := hb.slots.trans (j.wingSlots (!d))
  have lz := hz.slots.trans j.slots
  have ds : Disjoint A.slots B.slots := la.symm ▸ lb.symm ▸ bis.disjoint
  dsimp only [Floor.almanac]
  rw [eye.reg _ _ la, eye.reg _ _ lb, reg_Z _ lz]
  refine epi.morning.square epi.results.solvent cat ds (packet la) (packet lb) hz.subset
    (iso.mono fun _ hs => hs cat hz.subset ds)
    (.of_forall fun _ ax bx x y z tx ty => ?_)
  rw [eye.link, eye.link]
  simp only [Function.comp_apply]
  constructor
  · apply congrArg
    rw [← restrict ax d la]
    unfold atOne Spire.Stays.single
    rw [tx.pair]
  · apply congrArg
    rw [← restrict bx (!d) lb]
    unfold atOne Spire.Stays.single
    rw [ty.pair]

lemma paid : (Q).Paid where
  toBasic := j.basic
  slots := j.slots
  print := j.print vo eye_uni (fun d => ((show (Q).Basic from j.basic).good d).imprint)
  same := j.same
  mixed := j.mixed eye_uni

lemma bonus : (Q).Bonus where
  print := j.print vo eye_raw j.imprint_raw
  same := j.same_eye eye_raw
  mixed := j.mixed eye_raw
  labels := Still.labels

end Engaged
end Still
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

namespace Vetting

open scoped Ac

variable {p : Nat.Primes} [GenericKit.{0}] [VelocityKit.{0}] [Dust.ChartKit]
  {L : LabelKit} {R : RateAtlas L} {H : Fleet R p}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [StarTensor C] [WindowTensor C] [Subsingleton (Eval C)]
  {D : Vox R p C}

lemma holds (rig : H.Rigorous) (h : H.has D) : Vetting H D := by
  obtain ⟨v, r, _⟩ := rig.represented h
  exact ⟨fun j c gates range =>
    ⟨j.operating c gates, j.paid ⟨v, r⟩, j.bonus ⟨v, r⟩, j.warehouses range⟩⟩

end Vetting
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
