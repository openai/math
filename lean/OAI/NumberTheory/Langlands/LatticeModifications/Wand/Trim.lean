module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dab
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Paint
import OAI.NumberTheory.Langlands.LatticeModifications.Frac
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Cost of omitting a single pair
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open Filter _root_.Topology
open scoped Ac

set_option autoImplicit false

/-- All except one pair of workers, at fixed badge and index. -/
def omitWorker (b : Badge) (k : ℕ) : Reserve :=
  fun b' n => !(b == b' && k == n)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
    {r : Station I l y}

lemma omit_live (r : Station I l y) (U : UFrame I) (b : Badge) (k : ℕ) (A : Badges) :
    r.Live U (omitWorker b k) A := by
  intro _ _ _ _ n
  exact ⟨max (k+1) n, le_max_right .., by
    simp [omitWorker, (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ n)).ne]⟩

private lemma span_pos {Leg : Type} {c : ClockData Leg} {p ord x}
    (h : c.Bold p ord x) (i : c.Panel) :
    0 < c.span (c.bleed x) i := by
  induction h with
  | ink h _ => rw [c.bleed_ink]; exact h.basic.span_pos i
  | add _ _ a b => rw [map_add, map_add]; exact add_pos a b
  | smul _ r a => rw [map_smul, map_smul]; exact mul_pos r a

lemma wage_pos {P : Reserve} {A : Badges} (hr : r.Valid U A) (live : r.Live U P A) :
    0 < r.s0.wage r.x P A :=
  mul_pos (r.s0.sigma_pos A) (Finset.prod_pos fun _ hj =>
    S.clock.lenRR_pos _ (span_pos (Sconce.live_bold hr live hj)))

private lemma omit_width (b b' : Badge) :
    Tendsto (fun k => WorkerSet.width (omitWorker b k b'))
      atTop (𝓝 (WorkerSet.width ((⊤ : Reserve) b'))) := by
  let w k := omitWorker b k b'
  have h : Tendsto (fun k => WorkerSet.width (w k)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => WorkerSet.width_nn _) (g := fun k : ℕ => (2^k : ℝ)⁻¹)
      (fun k => ?_) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop
    exact WorkerSet.width_le_bit fun _ hi => by simp [w, omitWorker, hi.ne']
  have l := h.const_sub (WorkerSet.width ⊤)
  rw [sub_zero] at l
  refine l.congr fun k => ?_
  rw [sub_eq_iff_eq_add, ← WorkerSet.width_sup, sup_compl_eq_top]
  intro j hj
  simp [w, hj]

lemma omit_wage {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (s : Schedule c) (x : Badge → Chip) (A : Badges) (b : Badge) :
    Tendsto (fun k => s.wage x (omitWorker b k) A) atTop (𝓝 (s.wage x ⊤ A)) := by
  unfold Schedule.wage
  refine Tendsto.const_mul _ (tendsto_finsetProd _ fun j _ => ?_)
  have e : Continuous (fun y : c.Pigment → ℝ => c.lenRR 0 (c.bleed y)) :=
    c.continuous_lenRR continuous_const c.bleed.continuous_of_finiteDimensional
  refine (e.tendsto _).comp (f := fun k => s.dab x (omitWorker b k) (A.atSlot j)) ?_
  exact tendsto_finsetSum _ fun _ _ => ((omit_width b _).const_mul _).smul tendsto_const_nhds

private lemma rank_split (m : Micro) (b : Badge) {k} (hk : k < m.trunc) :
    (⊤ : TrimBits).rank m =
    m.tail ^ 2 * ((omitWorker b k).bits b).rank m := by
  let s := ((omitWorker b k).bits b).leaves m
  have h : sᶜ = {some (⟨k,hk⟩,true), some (⟨k,hk⟩,false)} := by
    ext (_ | ⟨i, _ | _⟩) <;> simp [s, Reserve.bits, omitWorker] <;>
      rw [Fin.ext_iff, eq_comm]
  have two : sᶜ.card = 2 := by simp [h]
  rw [TrimBits.rank, TrimBits.rank, ← pow_add, ← two, Finset.card_compl_add_card,
    TrimBits.top_leaves, Finset.card_univ]

private lemma mass_split (m : Badge → Micro) {A : Badges} {b} (hb : b ∈ A) {k}
    (hk : k < (m b).trunc) :
    (⊤ : Reserve).mass A m =
    (m b).tail ^ 2 * (omitWorker b k).mass A m := by
  unfold Reserve.mass
  rw [← Finset.mul_prod_erase _ _ hb, Reserve.top_bits, rank_split _ b hk]
  symm
  rw [← Finset.mul_prod_erase _ _ hb, ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  have : (omitWorker b k).bits a = ⊤ := by
    have ne := (Finset.mem_erase.mp ha).1
    ext
    · rfl
    · simp [omitWorker, ne.symm]
  rw [this, Reserve.top_bits]

variable [GenericKit.{0}] {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

variable {K : LabelKit} {R : RateAtlas K}

lemma omit_scale (r : Station I l y) (D : ∀ i, Vox R p (C i))
    (g : Gears) {A : Badges} {b} (hb : b ∈ A) {i : I} {k}
    (hk : k < (r.micro i b).trunc) :
    (r.capsule D g ⊤ A).mass i =
        (r.micro i b).tail ^ 2 * (r.capsule D g (omitWorker b k) A).mass i ∧
    (r.capsule D g ⊤ A).unit i =
        (r.micro i b).tail ^ 2 * (r.capsule D g (omitWorker b k) A).unit i := by
  simp only [Station.capsule, Reserve.unit, mass_split _ hb hk]
  exact ⟨mul_assoc _ _ _, mul_left_comm _ _ _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
