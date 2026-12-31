module

public import OAI.NumberTheory.Langlands.SampleSet
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import Mathlib.NumberTheory.Chebyshev

/-!
# Upper natural density supplies comparison samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.SampleSet

open _root_.Filter Topology Real

variable {F : Type} [Field F] [NumberField F]

/-- Upper natural density one of S among U (also allows empty U). -/
def UpperFull (U S : Set (FinPlace F)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ x : ℝ in atTop,
    ({v ∈ U \ S | (v.q : ℝ) ≤ x}.ncard : ℝ) ≤ ε * {v ∈ U | (v.q : ℝ) ≤ x}.ncard

set_option backward.isDefEq.respectTransparency.types false in
private theorem count_nat (x : ℝ) :
    ((PNT.ideals F).through x).card ≤ Nat.primeCounting ⌊x⌋₊ * Module.finrank ℚ F := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting, ← @Finset.card_attach _ (Nat.primesLE _)]
  let U := Nat.primesLE ⌊x⌋₊
  let V (p : U) := FinPlace.placesOver F ⟨p.val,(Nat.mem_primesLE.mp p.property).2⟩
  refine le_trans (Finset.card_le_card (t:=U.attach.biUnion V) ?_)
    (Finset.card_biUnion_le_card_mul U.attach V _ (fun p _ => FinPlace.card_placesOver_le ..))
  intro v hv
  have h : (v.q : ℝ) ≤ x := (PNT.ideals F).mem_through.mp hv
  have hp : v.p.val ∈ U := Nat.mem_primesLE.mpr ⟨v.p_le_q.trans (Nat.le_floor h), v.p.property⟩
  exact Finset.mem_biUnion.mpr ⟨⟨v.p.val,hp⟩,Finset.mem_attach _ _,by simp [V]⟩

theorem count_bound (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ U : Set (FinPlace F),
      ({v ∈ U | (v.q : ℝ) ≤ x}.ncard : ℝ) ≤ C * x / log x := by
  refine ⟨(log 4 + 1) * Module.finrank ℚ F, ?_, ?_⟩
  · have := log_pos (show (1:ℝ) < 4 by norm_num)
    have := Module.finrank_pos (R := ℚ) (M := F)
    positivity
  filter_upwards [Chebyshev.eventually_primeCounting_le zero_lt_one] with x hx U
  have h : {v ∈ U | (v.q : ℝ) ≤ x}.ncard ≤ ((PNT.ideals F).through x).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun v hv => (PNT.ideals F).mem_through.mpr hv.2)
      (Finset.finite_toSet _)
  calc
    _ ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Module.finrank ℚ F := by
      exact_mod_cast h.trans (count_nat x)
    _ ≤ ((log 4 + 1) * x / log x) * Module.finrank ℚ F := by gcongr
    _ = _ := by ring

variable {U S : Set (FinPlace F)}


set_option backward.isDefEq.respectTransparency.types false in
private theorem mass_eq (S : Set (FinPlace F)) (u R : ℝ) :
    ∃ A : Finset (FinPlace F),
      (∀ v ∈ A, v.q = v.p.val ∧ v ∉ S ∧ log v.q ∈ Set.Icc (u-R) (u+R)) ∧
      missingMass S u R = ∑ v ∈ A, log v.q / (v.q : ℝ) := by
  classical
  let W := (PNT.ideals F).window (Set.Icc (u-R) (u+R))
  refine ⟨W.filter (fun v => v.q = v.p.val ∧ v ∉ S), ?_, ?_⟩
  · intro v hv
    obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hv
    exact ⟨b,c, ((PNT.ideals F).mem_window (bddAbove_Icc)).mp a⟩
  · rw [Finset.sum_filter]
    simp [missingMass, PNT.Size.mass, W, mul_ite]

private theorem estimate {u R x : ℝ} (hx : 1 < x) (hu : u + R ≤ log x)
    (h : ∀ v : FinPlace F, v.q = v.p.val → u-R ≤ log v.q → v ∈ U) :
    0 ≤ missingMass S u R ∧
      missingMass S u R ≤ ({v ∈ U \ S | (v.q : ℝ) ≤ x}.ncard : ℝ) *
        (log x / exp (u-R)) := by
  obtain ⟨A,a,e⟩ := mass_eq S u R
  rw [e]
  constructor
  · exact Finset.sum_nonneg fun v _ =>
      div_nonneg ((PNT.ideals F).L_pos v).le ((PNT.ideals F).pos v).le
  have c : A.card ≤ {v ∈ U \ S | (v.q : ℝ) ≤ x}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (((PNT.ideals F).finite_le x).subset fun _ hv => hv.2)
    intro v hv
    obtain ⟨d,s,h₁,h₂⟩ := a v hv
    exact ⟨⟨h v d h₁,s⟩, (Real.log_le_log_iff ((PNT.ideals F).pos v)
      (by linarith)).mp (h₂.trans hu)⟩
  have l := (log_pos hx).le
  calc
    _ ≤ ∑ _v ∈ A, log x / exp (u-R) := Finset.sum_le_sum fun v hv => by
      obtain ⟨_,_,h₁,h₂⟩ := a v hv
      exact div_le_div₀ l (h₂.trans hu) (exp_pos _)
        ((le_log_iff_exp_le ((PNT.ideals F).pos v)).mp h₁)
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr

private theorem cutoff {P : FinPlace F → Prop} (h : ∀ᶠ v in degreeOne F, P v) :
    ∃ t : ℝ, ∀ v : FinPlace F, v.q = v.p.val → t ≤ log v.q → P v := by
  have f : {v | ¬ (v.q = v.p.val → P v)}.Finite :=
    eventually_degreeOne_iff.mp h
  obtain ⟨t,b⟩ := (f.image (fun v => log v.q)).bddAbove
  refine ⟨t+1,fun v d l => ?_⟩
  by_contra hv
  have : log v.q ≤ t := b ⟨v,fun e => hv (e d),rfl⟩
  linarith


private theorem many (h : UpperFull U S) {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ x : ℝ in atTop, ({v ∈ U \ S | (v.q : ℝ) ≤ x}.ncard : ℝ) ≤ ε * x / log x := by
  obtain ⟨C,hC,b⟩ := count_bound F
  apply ((h (ε / C) (by positivity)).and_eventually b).mono
  rintro x ⟨a,b⟩
  exact a.trans ((mul_le_mul_of_nonneg_left (b U) (by positivity)).trans_eq (by field_simp))

theorem of_upperFull (hU : ∀ᶠ v in degreeOne F, v ∈ U)
    (hS : ∀ v ∈ S, v.q = v.p.val) (h : UpperFull U S) :
    ∃ u, SampleSet S u := by
  have ex (n : ℕ) : ∃ x : ℝ,
      ({v ∈ U \ S | (v.q : ℝ) ≤ x}.ncard : ℝ) ≤ exp (-3*n) * x / log x ∧
        1 < x ∧ 2*n ≤ log x :=
    ((many h (exp_pos _)).and_eventually ((eventually_gt_atTop _).and
      (tendsto_log_atTop.eventually (eventually_ge_atTop _)))).exists
  choose x a b c using ex
  let u n := log (x n) - n
  have t : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ log (x n) - n by linarith [c n])
      tendsto_natCast_atTop_atTop
  refine ⟨u,hS,t,?_⟩
  obtain ⟨k,g⟩ := cutoff hU
  intro R _
  have bound : ∀ᶠ n in atTop, 0 ≤ missingMass S (u n) R ∧ missingMass S (u n) R ≤ exp (-n) := by
    filter_upwards [t.eventually (eventually_ge_atTop (k+R)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hu hn
    have h₁ : u n + R ≤ log (x n) := by unfold u; linarith
    obtain ⟨l,r⟩ := estimate (S:=S) (b n) h₁ (U:=U)
      (fun v d h => g v d (by linarith))
    refine ⟨l,r.trans ?_⟩
    have L := log_pos (b n)
    refine (mul_le_mul_of_nonneg_right (a n) (by positivity)).trans ?_
    rw [div_mul_div_comm, mul_comm _ (log _), mul_div_mul_left _ _ L.ne']
    have : x n = exp (u n + n) := by
      rw [show u n + n = log (x n) by unfold u; ring, exp_log (by linarith [b n])]
    rw [this, ← exp_add, ← exp_sub, exp_le_exp]
    linarith
  exact squeeze_zero' (eventually_and.mp bound).1 (eventually_and.mp bound).2
    (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)


def bands (F : Type) [Field F] [NumberField F] (n : ℕ) : Set (FinPlace F) :=
  {v | ∃ j : ℕ, n ≤ j ∧ |log v.q - 2 ^ j| ≤ j}

theorem of_band (d : ∀ v ∈ S, v.q = v.p.val) (n : ℕ)
    (h : ∀ᶠ v in degreeOne F, v ∈ bands F n → v ∈ S) :
    SampleSet S (fun j => 2 ^ j) := by
  have t : Tendsto (fun j : ℕ => (2:ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k,g⟩ := cutoff h
  refine ⟨d,t,?_⟩
  intro R _
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    t.eventually (eventually_ge_atTop (k+R))] with j hj hR hk
  obtain ⟨A,a,e⟩ := mass_eq S (2^j) R
  exact (e.trans (Finset.sum_eq_zero fun v hv => by
    obtain ⟨q,s,h₁,h₂⟩ := a v hv
    exact False.elim (s (g v q (by linarith) ⟨j,hj,abs_le.mpr ⟨by linarith,by linarith⟩⟩)))).symm

end OAI.NumberTheory.Langlands.SampleSet
