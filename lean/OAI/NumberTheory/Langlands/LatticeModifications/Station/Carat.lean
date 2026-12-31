module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gem
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.DrumRank
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Normalization of a gem
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Station
open Filter _root_.Topology Real

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
  {U : UFrame I} {r : Station I l y} {A : Badges} {k : ℕ} {b : Badge}

theorem unit_one_slot (q : Gears) (P : Reserve) (hr : r.Valid U A)
    (one : A.slots = {k}) (hf : r.Fast U A k b) :
    ∀ᶠ i in U.f, P.unit A q (r.s i) r.x (r.micro i) =
      q.boost S.clock.totalDim ((r.s i).ratio b) (r.x b) (r.micro i b) *
        (P.mass A (r.micro i) * r.facets q A i) := by
  have sub : A.atSlot k = A := Finset.ext fun z => by
    rw [Badges.mem_atSlot]
    exact and_iff_left_of_imp (fun hz => Finset.mem_singleton.mp
      (one ▸ (Finset.mem_image_of_mem Badge.slot hz : z.slot ∈ A.slots)))
  change FastestChip .. at hf
  rw [sub] at hf
  have h : ∀ᶠ i in U.f, ∀ z ∈ A, z ≠ b →
      (r.x z).speed (r.micro i z) < (r.x b).speed (r.micro i b) := by
    refine (eventually_all_finset _).mpr (fun z hz => eventually_all.mpr fun ne => ?_)
    filter_upwards [((hf.2 z hz ne).speed (hr.flight.big _ hf.1)
      (hr.flight.big _ hz)).eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact (div_lt_one (Chip.speed_pos ..)).mp hi
  filter_upwards [h] with i hi
  have e : ∏ z ∈ A, q.cost (r.x z) (r.micro i z) =
      A.mass (r.micro i) * r.facets q A i := by
    rw [Badges.mass, facets, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun _ _ => mul_assoc ..)
  rw [Reserve.unit,Badges.unit,one,Finset.prod_singleton,sub,
    q.unit_eq _ _ _ _ hf.1 hi,e]
  field_simp

lemma value_tends (hr : r.Valid U A) (one : A.slots = {k}) (hb : b ∈ A.atSlot k) :
    Tendsto (fun i => (r.s i).weight A * (∏ j, r.walk b j) /
      (r.s i).ratio b) U.f (𝓝 (r.s0.sigma A)) := by
  obtain ⟨hmem,rfl⟩ := Badges.mem_atSlot.mp hb
  have tw := (tendsto_finsetSum A (fun b hb => hr.s.score b hb)).neg.rexp
  have tr : Tendsto (fun i => (r.s i).ratio b) U.f (𝓝 (r.s0.ratio b)) := by
    unfold Schedule.ratio
    apply Tendsto.mul
    · unfold ClockData.vol
      exact tendsto_finsetProd _ fun j _ =>
        ((tendsto_pi_nhds.mp (hr.s.reference b hmem)) j).rexp.pow _
    · unfold ClockData.speed ClockData.len
      refine tendsto_finsetProd _ fun j _ => ?_
      exact (((tendsto_pi_nhds.mp (hr.s.color b hmem)) _).rexp.inv₀ (exp_pos _).ne').pow _
  have e : r.s0.ratio b = r.s0.vol A * ∏ j, r.walk b j := by
    simp [Schedule.ratio,Schedule.vol,one, Fintype.prod_sigma,ClockData.Osc,
      walk,ClockData.spreadAxes]

  have eq : r.s0.sigma A = r.s0.weight A * (∏ j, r.walk b j) / r.s0.ratio b := by
    rw [Schedule.sigma, div_eq_div_iff (by positivity) (by positivity),e]
    ring
  rw [eq]
  exact (tw.mul_const _).div tr (by positivity)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  (f : Fleet R p) (D : ∀ i, Vox R p (C i)) (P : Reserve) (d : Drum S I) (t : d.Tape A)

local notation "q" => f.gears S.chassis
local notation "c" => d.capsule r D q P A t

lemma gem_ratio (hr : r.Valid U A) (one : A.slots = {k}) (hf : r.Fast U A k b) :
    Tendsto (fun i => r.cashbox q A c i / (c).unit i / r.sideMass i b *
      ∏ j, ((r.x b).speed (r.micro i b) * r.walk b j)) U.f (𝓝 (r.s0.sigma A)) := by
  refine (value_tends hr one hf.1).congr' ?_
  filter_upwards [unit_one_slot q P hr one hf] with i hi
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,ClockData.card_osc,
    cashbox,Drum.capsule,capsule,Drum.stretch_eq]
  rw [hi,Gears.boost,
    show r.sideMass i b = (q).mu (r.x b) (r.micro i b) by rfl]
  have := r.facets_pos q A i
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.Station
