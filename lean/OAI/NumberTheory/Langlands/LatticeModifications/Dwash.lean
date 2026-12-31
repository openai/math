module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Color
public import OAI.NumberTheory.Langlands.LatticeModifications.LanderPostage
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance

/-!
# Wages for moving weather
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander
open Filter Supply Costume
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  {f g : Face} {t : Terrain l y}

lemma climate_epoch {T Y : I → Terrain l y} (d : U.Epoch)
    (rows : ∀ᶠ i in U.f, Terrain.Climate (d.inn i) f T (Y i))
    (c : Terrain.Climate U f T t) :
    Terrain.Climate U f Y t :=
  let pr : (Σ _i : I, I) → I := Sigma.snd
  have w : Tendsto pr (U.bind d.inn).f U.f := tendsto_def.2 fun _ h => d.eventually_iff.mp h
  Terrain.climate_of_rows rows (c.pullFamily w)

namespace Shooting

open CategoryTheory.Langlands

open Custodian

variable [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {Pch : Legend.Patch l} {dimmer : Finset ℕ → ℝ → ℝ}
  {a : Shooting x U y}
  {Z : Finset ℕ} {σ : Type} {G : Legend l y Z σ}

def Holds (a : Shooting x U y) (Pch : Legend.Patch l)
    (f : Face) (G : Legend l y Z σ) : Prop :=
  ∀ᶠ i in U.f, ∃ v, a.Weather f i v ∧ Pch.OpenAt G v.venue

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma holds_near (w : Terrain.Season.In f a.T a.epoch) (c : Terrain.Climate U f a.T t)
    (n : Terrain.NearFit f t {x | Pch.OpenAt G x.venue}) : a.Holds Pch f G := by
  have k := n.after (b := .id U) c w.id
  exact k.mono fun _ ⟨v,o,fit,cl⟩ => ⟨v,⟨cl,fit⟩,o⟩

lemma Wages.loose [PrintingKit] (w : a.Wages H Pch dimmer f)
    (c : Terrain.Climate U f a.T t)
    (ne : g.Nonempty) (sub : g ⊆ f) (zs : Z = g.slots)
    (holds : a.Holds Pch f G) {lit} : (a.period H g G t lit).Loose := by
  have := (show Nonempty (Terrain l y) from ⟨t⟩)
  obtain ⟨D,d,hi⟩ := eventually_iff_exists_mem.mp holds
  choose! Y hY using hi
  have ae := (eventually_mem_set.mpr d).mono hY
  have lim := climate_epoch a.epoch (ae.mono fun _ h => h.1.climate) c
  obtain ⟨_,_,_,hon,_⟩ := ae.exists
  have st : a.Stores H g.slots (a.booklet H G) := by
    rw [← zs]; exact a.stores_booklet _ _
  refine {
    sound := hon.sound
    debit := hon.no_credit
    free := hon.free
    sleeve := .of_forall w.ground.sleeve
    printing := w.printing _
    imprint := w.imprint₁ ne sub st
    extensive := ?_
    varying := ⟨dimmer Z,fun i A => G.paint (Y i) g (A.dyes g),?_,?_⟩ }
  · intro x u white le
    exact hon.paint (c.toLegal.mono sub)
      (by rw [zs]; exact focused (a.station g) white le)
  · exact (ae.and w.episodes).mono fun _ ⟨⟨w,o⟩,k⟩ => (k _ w).palette ne zs o
  · intro A s
    exact G.climate_paint (lim.mono sub)
      ((PrintingKit.claims (w.printing g)).width s.toPlainPage s.attained.tendsto)

end Shooting

end Lander

namespace Custodian.Period

open PIT

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {s : PIT.Station I}
  {σ : Type} {O : Pillar.Orchard σ} {q : Period s h O}

lemma Loose.onDial (w : q.Loose) (k : Dials I) : (q.dial k).Loose := by
  obtain ⟨d,wash,trusted,moves⟩ := w.varying
  refine ⟨w.sound,w.debit,w.free,w.sleeve,w.printing.dial k,w.imprint.dial k,
    w.extensive,d,wash,trusted,fun A u => moves A ?_⟩
  exact ⟨⟨u.toAllowed,u.plain,u.supports,u.slots⟩,⟨u.attained.current,u.attained.tendsto⟩⟩

end Custodian.Period
end OAI.NumberTheory.Langlands.LatticeModifications
