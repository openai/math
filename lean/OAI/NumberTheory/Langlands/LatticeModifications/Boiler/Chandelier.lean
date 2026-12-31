module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio.Flashbulb
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.OnAir
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic

/-!
# Display lights

The profitable free songs on a stage can all be photographed,
even paired on the dance floor when the sectors add. No charge loss
on any of the smaller aperture marks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open CategoryTheory.Langlands

open Mirror Filter Hum
open scoped Ac ENNReal
open Custodian (Books Wallet Register)


variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {g : I → Gear}
  {b : Books g} {M : Type*}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {r : Station I l y} {v : Viewport U}

variable {O : BoxOffice C r v} {W : Wallet U g M b}
  {Z : Finset ℕ} {ok : Badges → Prop} {pic : O.Still M}
variable [∀ i, Subsingleton (Eval (C i))]
variable {T : Set Crystal.Tolerance} {act : M → ℝ} {q : Cue M} {h : ℝ}
variable {u : Transmitter O W Z ok pic} (s : Stage u T act q h)
local notation "ρ" => s.V.prodSnd U
local notation "ι" => S.Pegboard Z
local notation "n" => Fintype.card (S.Pegboard Z)

namespace Stage

structure Lit (z : Role W act q h) : Prop where
  dim : 0 < n
  hired : s.Hired z
  top : z.job.cap = ⊤
  money : 0 < q.budget
  full : z.prize = h * (q.budget * vol n z.radius)

namespace Lit
variable {s} {a : Role W act q h} (g' : s.Lit a)
include g'
local notation "X" => s.song g'.hired

lemma spent : q.budget = s.w := by
  refine le_antisymm ?_ s.budget
  apply le_of_mul_le_mul_right _ (vol_pos n (s.positive a))
  apply le_of_mul_le_mul_left _ s.pos
  rw [← g'.full, ← s.cost g'.hired]
  exact (X).cost_le (s.positive a) le_rfl

def ticket : (X).window.Ticket where
  d_pos := g'.dim
  density_pos := by rw [(X).density,← g'.spent]; exact g'.money
  B := a.radius
  B_pos := s.positive a
  H := h
  H_pos := s.pos
  a := (X).watt
  t := (X).table
  floor := (X).floor
  load p := ((X).invoice p).load
  full := by
    rw [(X).density.trans g'.spent.symm]
    change h * (_ * vol n a.radius) ≤ _
    rw [← g'.full, ← s.cost g'.hired, (X).cost_eq,
      ← (X).mark_eq (p := a.radius) le_rfl]
    simp [Ballad.mark,gap_eq]

abbrev bulb : (X).radio.Bulb s.fair.light.e ι where
  screen := (s.fair.photos _ (s.eligible a)).screen g'.ticket
  base := (X).s.base
  marks p := ((X).mark p).val
  shows := by
    have top : (X).s.cap = ⊤ := funext fun _ => congrFun g'.top _
    have base : (X).radio.signal (X).s.base = ((X).mark a.radius).val := by
      rw [(X).mark_eq (p := a.radius) le_rfl]
      exact (X).base
    rw [← top,(X).cap,base]
    exact (s.fair.photos _ (s.eligible a)).shows g'.ticket

abbrev dancer := g'.bulb.dancer

lemma radius : g'.bulb.screen.B = a.radius :=
  (s.fair.photos _ (s.eligible a)).B g'.ticket

lemma density : g'.dancer.frame.mask.u = q.budget :=
  ((s.fair.photos _ (s.eligible a)).u g'.ticket).trans ((X).density.trans g'.spent.symm)

lemma rolls : g'.dancer.Rolls (s.fair.light.e.s ∘ Prod.fst)
    (s.fair.light.e.η ∘ Prod.fst) :=
  g'.bulb.rolls (fun _ => u.width _)


local notation "V" => s.fair.light.W
local notation "π" => s.fair.light.W.prodSnd (s.V.prod U)

lemma meter (l : I → ℝ) (hl : (W a.A).money.unit =ᶠ[U.f] l) :
    ∀ᶠ j in ((V).prod (s.V.prod U)).f,
      g'.dancer.m j = s.fair.light.e.η j.1 * l (ρ j.2) := by
  filter_upwards [(π).tendsto.eventually ((X).meter.symm.trans ((ρ).tendsto.eventually hl))]
    with j hj
  exact ((X).radio.zoom_meter _ j).trans (congrArg (_ * ·) hj)

lemma mask {m} (hm : m ≤ a.radius) :
    ∃ H, (X).s.base ≤ H ∧ (X).Wears m H ∧ g'.dancer.Marked (dub π H) m := by
  obtain ⟨H,hH⟩ := (X).radio.signal_onto ((X).wears_bot m)
  have sig : (X).voice.stamp ((X).s.base ⊔ H) = ((X).mark m).val := by
    rw [(X).voice.stamp_sup]
    change _ ⊓ (X).radio.signal H = _
    rw [hH]
    exact inf_eq_right.mpr ((X).wears_base m)
  exact ⟨_,le_sup_left,sig.ge,g'.bulb.marked (hm.trans_eq g'.radius.symm) sig⟩

lemma mask_top (m) : g'.dancer.Marked ⊤ m := by
  apply inf_le_of_left_le
  apply sup_le
  · apply Crystal.Screen.lo_le
    exact measurableSet_simplex ..
  · exact g'.dancer.fit_lo.trans (Crystal.Screen.lo_le _ (measurableSet_simplex ..))


lemma tango {d e} (j : s.Lit d) (k : s.Lit e)
    (tunes : Crystal.Tunes T) (m : a.Mix d e)
    (sum : e.radius = a.radius + d.radius)
    (dom : BoxOffice.Dominates r U Z a.A e.A) :
    g'.dancer.Tango s.fair.light.Q (dub π (dub ρ (b.mul a.A d.A e.A))) j.dancer k.dancer :=
  let duet := s.duet g'.hired j.hired k.hired m
  g'.bulb.tango j.bulb k.bulb tunes duet.sync.follows
    (s.fair.snap (s.eligible a) (s.eligible d) (s.eligible e) m.cat dom
      g'.ticket j.ticket k.ticket rfl rfl sum duet.adds duet.feed duet.sees)

end Lit

open scoped _root_.Topology in
lemma thin {δ : ℝ} (hd : 0 < δ) (p : I → ℝ) (bound : ∃ w, 0 < w ∧ ∀ᶠ i in U.f, w ≤ p i) :
    ∀ᶠ j in (s.fair.light.W.prod (s.V.prod U)).f,
      s.fair.light.e.s j.1 + s.fair.light.e.η j.1 ≤ δ * p (ρ j.2) := by
  obtain ⟨w,pos,ev⟩ := bound
  have e := (s.fair.light.e.zero.add s.fair.light.e.slim).eventually
    (ge_mem_nhds ((add_zero _).trans_lt (mul_pos hd pos)))
  exact e.mono fun _ k => ((ρ).tendsto.eventually ev).mono
    fun _ l => k.trans (mul_le_mul_of_nonneg_left l hd.le)

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
