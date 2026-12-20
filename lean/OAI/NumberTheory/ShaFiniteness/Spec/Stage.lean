module

public import OAI.NumberTheory.ShaFiniteness.Spec.Action
public import OAI.NumberTheory.ShaFiniteness.Spec.Theta
public import OAI.NumberTheory.ShaFiniteness.Spec.Starter
import OAI.NumberTheory.ShaFiniteness.Spec.Closure
import OAI.NumberTheory.ShaFiniteness.Spec.Pole
import OAI.NumberTheory.ShaFiniteness.Spec.Avoid
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# One common field and arena
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Filter Module

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]

/-- A single request field, before taking the batch. -/
structure Source (E : Geo) (S : Finset Nat.Primes) (u : Param) (p : Nat.Primes)
    (L : Amb) [NumberField L] : Prop where
  grid_le : grid u.D ≤ Defined E L
  unram : Unram L p
  logdeg : log (finrank ℚ L) ≤ u.P ^ 110
  disc : rdLog L ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ e : Pad q, localDiff L e ≤ u.L * √u.L

def mark : u.Γ →+ Pt :=
  (grid u.D).subtype.comp Grid.ofPair.toAddMonoidHom

lemma mark_grid (t : u.Γ) : mark t ∈ grid u.D := (Grid.ofPair t).property

structure Centered (B : Arena E u K) : Prop where
  iso (t) : (B.iso t).val = mark t
  act (σ) (t) : mark (B.action σ t) = E.auto (above σ) (mark t)

/-- Status of a single request field inside the final arena. -/
structure Ready (B : Arena E u K) (L : Amb) [NumberField L] : Prop where
  le : L ≤ K
  disc : rdLog L ≤ u.P ^ 900
  protect : ∀ q, B.Hot q → ¬Unram L q →
    Opens K q B.theta ∧ diffLog K q ≤ 2 * (log q.val + u.P ^ 110)

structure Pole (B : Arena E u K) (Z : Set Pt) (b : Pt) : Prop where
  mem : b ∈ Defined E K
  tors : IsOfFinAddOrder b
  avoid : B.Avoid b
  add : ∀ z ∈ Z, B.Avoid (b+z)

def Wide (E : Geo) (S : Finset Nat.Primes) (u : Param) : Prop :=
  ∀ (p : Nat.Primes), p ∉ S → u.P ≤ log p.val → log p.val ≤ 2*u.P →
  ∀ {ι : Type} [Finite ι] [Nonempty ι] (L : ι → Amb) [∀ i, NumberField (L i)],
    (∀ i, Source E S u p (L i)) →
  ∀ Z : Set Pt, Z.Finite → (∀ z ∈ Z, z ∈ Algebraic E) →
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K)
      (B : Arena E u K) (b : Pt),
      B.p = p ∧ Centered B ∧ Pole B Z b ∧ ∀ i, Ready B (L i)

attribute [local instance] pads

variable {S : Finset Nat.Primes}


private lemma starter_exc (E : Geo) (S : Finset Nat.Primes) :
    ∀ᶠ u in large, ∀ q ∈ S, ∀ e : Pad q, localDiff (starter E) e ≤ u.L * √u.L := by
  rw [eventually_all_finset]
  intro q _
  filter_upwards [Param.tendsto_L.eventually
    (eventually_ge_atTop (log q.val + log (finrank ℚ (starter E))))] with u hu e
  exact (Pads.localDiff_bound ..).trans (hu.trans (by money only))

private lemma room (S : Finset Nat.Primes) :
    ∀ᶠ u in large, ∑ q ∈ S, (2*(u.L * √u.L) + 2 * fee S q) ≤ u.L ^ 2 := by
  filter_upwards [
    Param.tendsto_L.eventually (eventually_ge_atTop ((S.card:ℝ)^4)),
    Param.tendsto_L.eventually (eventually_ge_atTop (∑ q ∈ S, 2 * fee S q))
  ] with u hu h
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  grw [h]
  money only [hu]


theorem wide (hS : Suitable E S) : ∀ᶠ u in large, Wide E S u := by
  classical
  filter_upwards [starter_exc E S, room S] with u hstart hroom
  intro p hp hlo hhi ι _ _ L _ hL Z hf hz
  -- Normal closure; then the unit; finally the pole.
  let F := starter E
  let K₀ := batch F L
  obtain ⟨U,hU⟩ := out_finset (cofinite_unram K₀)
  let T := insert p (S ∪ U)
  obtain ⟨K₁,_,_,θ,h₁,hθ,hu,ha,ht⟩ := theta K₀ T
  obtain ⟨K,_,_,b,h₂,hc,hfee,hb,htors,havoid⟩ :=
    pole E K₁ S T hS.good (insert 0 Z) (hf.insert 0) (by
      rintro z (rfl|h)
      · exact (Algebraic E).zero_mem
      · exact hz z h)
  have hpT : p ∈ T := Finset.mem_insert_self ..
  have hunram : Unram K p := (hc p hpT hp).unram <| (ht p hpT).1.unram <|
    batch_unram F L (hS.unram p hp) (fun i => (hL i).unram)
  have hexc : ∑ q ∈ S, diffLog K q ≤ u.L ^ 2 := by
    apply le_trans _ hroom
    apply Finset.sum_le_sum
    intro q hq
    have hqT : q ∈ T := by simp [T,hq]
    exact (hfee q hq).trans (add_le_add ((ht q hqT).1.cost.trans
      (batch_bound F L (hstart q hq) (fun i => (hL i).exc q hq))) le_rfl)
  have hfK : F ≤ K := (base_le F L).trans (h₁.trans h₂)
  have hlK (i) : L i ≤ K := (batch_le F L i).trans (h₁.trans h₂)
  have hD : grid u.D ≤ Defined E K :=
    let i : ι := Classical.ofNonempty
    (hL i).grid_le.trans (Defined.mono (hlK i))
  obtain ⟨b15,h15⟩ := exists_order 15 (by decide)
  -- One arena for the entire list.
  let B : Arena E u K :=
    { p := p
      p_good := hS.good p hp
      p_large := hlo
      p_small := hhi
      unram := hunram
      imag := ⟨⟨_,hfK (starter_I E)⟩,Subtype.ext Complex.I_sq⟩
      theta := ⟨θ,h₂ hθ⟩
      theta_unit := fun q v => by
        obtain ⟨e,rfl⟩ := padRes_surjective _ _ v
        exact hu q e
      theta_arch := fun v => by
        obtain ⟨g,hg⟩ := embC_surjective K v.toRatAlgHom
        exact le_of_eq_of_le (congrArg _ (AlgHom.congr_fun hg _).symm) (ha g)
      exc := S
      exc_good := hS.good
      exc_cost := hexc
      grid_le := hD
      iso := Grid.ofPair
      b15 := b15
      b15_mem := Defined.mono hfK (starter_grid E (grid_of_order h15))
      b15_order := h15
      action := action E Grid.ofPair
      action_inertia := fun q hq => action_eq E Grid.ofPair hD (hS.good q hq) }
  have avoid (z) (hz : z ∈ insert 0 Z) : B.Avoid (b+z) := by
    rintro q (rfl|⟨hq,h⟩)
    · exact havoid z hz _ hp (Or.inl hpT)
    · exact havoid z hz q hq (Or.inr h)
  refine ⟨K, inferInstance, inferInstance, B, b, rfl, ⟨fun _ => rfl, action_def E Grid.ofPair⟩,
    ⟨hb,htors, by simpa using avoid 0 (Set.mem_insert ..),
      fun z hz => avoid z (Set.mem_insert_of_mem _ hz)⟩,
    fun i => ⟨hlK i, (hL i).disc, ?_⟩⟩
  -- At involvement primes, both enlargements were calm.
  intro q hq hn
  have hs : q ∉ S := hq.1
  have hqU : q ∈ U := by
    by_contra h
    exact hn (Pads.unram_mono (batch_le F L i) (hU q h))
  have hqT : q ∈ T := by simp [T,hqU]
  refine ⟨(hc q hqT hs).opens (ht q hqT).2,
    (hc q hqT hs).cost.trans ((ht q hqT).1.cost.trans (batch_bound F L ?_ ?_))⟩
  · intro e
    change localDiff (starter E) e ≤ _
    rw [Pads.unram_iff.mp (hS.unram q hs) e]
    money only [q.property.one_lt]
  · exact fun j e => (Pads.localDiff_bound ..).trans (add_le_add le_rfl (hL j).logdeg)

end OAI.NumberTheory.ShaFiniteness.Spec
