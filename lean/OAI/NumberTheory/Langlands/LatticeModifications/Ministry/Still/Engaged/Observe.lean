module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Arrival
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Scene
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# Blending at static shots; era book separation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open CategoryTheory.Langlands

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

lemma same :
    (a.floor H v e lit g k).Same g (a.floor H v e lit g k).Z := by
  filter_upwards [j.episodes] with i hi α β γ u v' w cat
  rw [reg_Z _ (u.slots.trans j.slots), reg_Z _ (v'.slots.trans j.slots),
    reg_Z _ (w.slots.trans j.slots)]
  exact ⟨_,Spark.reg_blend _ _ _ (hi.morning.good.mono fun _ g => g.mono w.subset)
    cat cat.slots_left cat.slots_right _ (.of_forall fun _ _ => ⟨rfl,rfl⟩)⟩

variable {X : Type*} {b : Bool → Booklet a.shot.h a.shot.b X}
  {loc : Bool → s.q.Pair → X} {dir : Bool → s.Pair → X}

lemma same_eye (eye : a.Eye H v b loc dir) (d) :
    (a.floor H v e lit g k).Same (g.onSlots {s.slot d}) (b d) := by
  filter_upwards [j.episodes] with i hi α β γ u v' w cat
  rw [eye.reg d _ (u.slots.trans (j.wingSlots d)), eye.reg d _ (v'.slots.trans (j.wingSlots d)),
    eye.reg d _ (w.slots.trans (j.wingSlots d))]
  exact ⟨_,Spark.reg_blend _ _ _ (hi.morning.good.mono fun _ g => g.mono w.subset)
    cat cat.slots_left cat.slots_right _ (.of_forall fun _ _ => ⟨rfl,rfl⟩)⟩

lemma mixed (eye : a.Eye H v b loc dir) (d) :
    (a.floor H v e lit g k).Mixed d (b d) (dir d) := by
  rw [eye.link]
  filter_upwards [j.episodes] with i hi α β γ u v' w cat
  rw [reg_Z _ (u.slots.trans j.slots), eye.reg d _ (v'.slots.trans (j.wingSlots d)),
    reg_Z _ (w.slots.trans j.slots)]
  refine ⟨_,Spark.reg_blend _ _ _ (hi.morning.good.mono fun _ g => g.mono w.subset)
    cat cat.slots_left cat.slots_right _ (.of_forall fun _ p => ⟨rfl,?_⟩)⟩
  exact congrArg (loc d) (restrict _ _ _ _ p)

lemma separates :
    ∀ᶠ i in U.f, ∀ᶠ n in (a.shot.year i).f,
      (a.shot.b n).Separates (a.shot.mask i) := by
  filter_upwards [j.booked.under.valid.tray_frozen,
    a.d.epoch.eventually_iff.mp (j.age.sound.and j.booked.ok.tray)] with i frozen recs
  filter_upwards [frozen,recs] with n h ⟨sound,b⟩
  have m : (a.m.tray n).badges = a.shot.mask i := by
    rw [b]
    simpa only [Tray.badges_eraseZoom] using congrArg Tray.badges h
  rw [← m]
  intro A B C h
  exact (j.warm.ready.valid _ sound).separates h

end Engaged
end Still
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
