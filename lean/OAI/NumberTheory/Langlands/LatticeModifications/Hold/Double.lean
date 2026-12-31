module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.CacheAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Horizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FairFundAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Wings
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Dock
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Post.Carve
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Irrigate

/-!
Binary payment by crane drill.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
open Cache.Freight

variable {c : Rider x U m Y}

lemma nonneg {p w y a} (h : Wave x U m X p w y a) : 0 ≤ a :=
  ge_of_tendsto h.mass (.of_forall fun _ => mul_nonneg (weight_nonneg ..) ((m.station U X).unit_pos ..).le)

lemma Staffed.can_fund (s : Staffed x U m X) {a : ℝ} (ha : 0 ≤ a) :
    ∃ v : Battery (x.machine m), Pace (m.station U X) v a := by
  obtain ⟨_, _, _, ag⟩ := s
  obtain ⟨k, g⟩ : ∃ k : I → ℕ, Tendsto k U.f atTop := ⟨_, ag.decks.growing⟩

  choose q lo hi using fun i => exists_rat_btwn
    (show a < a + 1 / ((k i : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
  refine ⟨fun i => (x.scenery i).stampAux (q i), ?_⟩
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp g |>.const_add a
  rw [add_zero] at h
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => (lo i).le) (fun i => (hi i).le)
  apply t.congr'
  filter_upwards [ag.scenery.aux] with i z
  have p : 0 < (q i : ℝ) := ha.trans_lt (lo i)
  exact (z _ (by exact_mod_cast p)).symm

namespace Car
variable [Serre.Available.{0}] {r : Rig c}

abbrev post (p : Car r) (w u : Qty) (a b : ℝ) : Post c where
  Z := r.Z
  width := w + u
  mass := a * b
  a := p.deck
  seat := p.seat
  route := p.gate.route

variable {p : Car r} {w u : Qty} {a b : ℝ} (h : p.Fit w u a b) {d : Crane r} (f : d.Funded a b)
include h f

lemma wing {g : c.V} {t : ℚ} (tp : 0 < t) (s : d.drill.Cast g (t•(w + u))) :
    d.Full g (t•w) (t•u) a b :=
  f.full (white h.wave.white tp) (sunny_mul h.bloom.sunny tp) (by rwa [← smul_add])

variable [Horizontal] [TowKit]

lemma run : (p.post w u a b).Runs d.drill where
  cold := r.cold
  purse := f.pace
  good := h.good
  wave := ⟨_, h.deck_wave⟩
  lands {t g} tp s := by
    have j := wing h f tp s
    have wa := j.fit.deck_wave
    rw [← smul_add] at wa
    exact ⟨j.fit.good, ⟨_, wa, j.years⟩, folded_iso r.seam j.fit s.fits j.seam⟩
  wins {z g} win s :=
    let j := f.full h.wave.white h.bloom.sunny s
    (Fit.wins_iff z h j.fit).mp win
  moves {s t g g'} sp tp i j k := by
    have l := wing h f sp i
    have l' := wing h f tp j
    exact folded_moves (f := k.shoot.tape) r.seam l.fit l'.fit i.fits l.seam l'.seam
      (k.legal.supports.mono fun _ h _ _ => h) (d.year_le k.legal.width)

omit f in
lemma paid [FairFundAPI] : (p.post w u a b).Pays := by
  obtain ⟨v, k⟩ := r.lot.left.can_fund (nonneg h.wave)
  let d : Crane r := ⟨v, p.v.aux⟩
  exact (run h (d := d) ⟨k, h.bloom.ranks⟩).pays

end Car

public theorem binary_pays [Serre.Available.{0}] [Horizontal] [TowKit] [FairFundAPI]
    (ready : c.Ready) (e : Estate x U m X Y Z) (d : Bool)
    {P w y a} (static : Wave x U m X P w y a)
    {v b} (here : c.Here v) (rank : Ranks U v b) :
    (binary c Z d P w a v b).Pays :=
  Car.paid (r := ⟨X, Z, d, ready, e⟩) (p := ⟨P, y, v⟩) (w := w) (u := c.width v) (a := a) (b := b)
    ⟨static, here.bloom rank⟩

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
