module

public import OAI.NumberTheory.Langlands.Witt.FrameResidue
public import OAI.NumberTheory.Langlands.Witt.Laurent.Fil

/-!
# p-adic filtration of bracket quotients of frames

The mixed filtration `Frame.fil s i` tests p-adic order after reduction
at bracket depth `s`. This is weaker than the completion topology defining
`Frame`; nonetheless frames are complete separated for this filtration.
-/

namespace OAI.NumberTheory.Langlands.Witt.Frame

open ArithmeticGeometry.Langlands
open Filter

section
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

local notation "L" => Laurent p (unitBall R)
local notation "J" => Laurent.bracket p R
local notation "A" => WittVector p (unitBall R)
local notation "D" => Frame p R

@[expose] public section

variable (p R) in
/-- The subgroup of frames of p-adic order ≥ i modulo the bracket ideal of depth s. -/
def fil (s : ℝ) (i : ℤ) : AddSubgroup D where
  carrier := {x | ∃ a : L, a.Fil i ∧ eval s x = eval s (of a)}
  zero_mem' := ⟨0, Laurent.zero_fil _, by rw [map_zero of]⟩
  add_mem' := by
    rintro x y ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    exact ⟨a+b, ha.add hb, by rw [map_add, he, hf, map_add, map_add]⟩
  neg_mem' := by
    rintro x ⟨a,ha,he⟩
    exact ⟨-a, ha.neg, by rw [map_neg, he, map_neg, map_neg]⟩

variable {x y : Frame p R} {s t : ℝ} {i j : ℤ}

local notation "U" => fil p R

lemma mem_fil :
    x ∈ U s i ↔ ∃ a : L, a.Fil i ∧ x - of a ∈ ideal p R s := by
  simp_rw [sub_mem_ideal]
  rfl

lemma ideal_le_fil (hx : x ∈ ideal p R s) (n : ℤ) : x ∈ U s n :=
  ⟨0, Laurent.zero_fil _, by rw [map_zero, map_zero, mem_ideal.mp hx]⟩

lemma fil_anti (hs : s ≤ t) (hi : i ≤ j) : U t j ≤ U s i := by
  intro x hx
  obtain ⟨a, ha, he⟩ := mem_fil.mp hx
  exact mem_fil.mpr ⟨a, ha.weaken hi, ideal_anti hs he⟩

lemma exists_fil (x : D) (s : ℝ) : ∃ i, x ∈ U s i := by
  obtain ⟨a,ha⟩ := approx x s
  obtain ⟨i,hi⟩ := a.exists_fil
  exact ⟨i, mem_fil.mpr ⟨a, hi, ha⟩⟩

lemma mul_mem_fil (hx : x ∈ U s i) (hy : y ∈ U s j) : x*y ∈ U s (i+j) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  exact ⟨a*b, ha.mul hb, by rw [map_mul, he, hf, map_mul, map_mul]⟩

lemma one_mem_fil : 1 ∈ U s 0 := ⟨1, Laurent.one_fil, by rw [map_one of]⟩

lemma frob_mem_fil (hx : x ∈ U s i) : frob x ∈ U (p*s) i := by
  obtain ⟨a, ha, he⟩ := mem_fil.mp hx
  refine mem_fil.mpr ⟨Laurent.frob a, Laurent.fil_frob.mpr ha, ?_⟩
  rw [← frob_of, ← map_sub]
  exact frob_mem_ideal.mpr he

lemma ideal_of_fil (h : ∀ i, x ∈ U s i) : x ∈ ideal p R s := by
  obtain ⟨a, ha⟩ := approx x s
  have he := sub_mem_ideal.mp ha
  rw [mem_ideal, he, ← mem_ideal, of_mem_ideal, Laurent.mem_bracket]
  intro i
  obtain ⟨b,hb,hf⟩ := h (i+1)
  have hfil : (a-(a-b)).Fil (i+1) := by simpa
  rw [Laurent.fil_sub_iff.mp hfil i (lt_add_one i)]
  have : a-b ∈ J s := by
    rw [← of_mem_ideal, map_sub, sub_mem_ideal, ← he, hf]
  exact Laurent.mem_bracket.mp this i

lemma zero_of_fil (h : ∀ s i, x ∈ U s i) : x = 0 := sep fun s => ideal_of_fil (h s)

end

private theorem complete_aux (a : ℕ → L)
    (h : ∀ n : ℕ, (a (n+1) - a n).Fil n) :
    ∃ b, ∀ n : ℕ, (b - a n).Fil n := by
  let f (i : ℤ) := (a (i+1).toNat).digit i
  have hd (i : ℤ) (n : ℕ) (hi : i < n) : f i = (a n).digit i := by
    induction n, (show (i+1).toNat ≤ n by omega) using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [ih (by omega), Laurent.fil_sub_iff.mp (h n) i (by omega)]
  obtain ⟨j,hj⟩ := (a 0).exists_fil

  obtain ⟨b,hb⟩ := Laurent.exists_digit (p := p) f
    ⟨min j 0, fun i hi => (hd i 0 (by omega)).trans (hj i (by omega))⟩
  exact ⟨b, fun n => Laurent.fil_sub_iff.mpr fun i hi => (hb i).trans (hd i n hi)⟩

local notation "U" => fil p R

private theorem complete_step (s : ℝ) (a : ℕ → D)
    (h : ∀ n : ℕ, a (n+1) - a n ∈ U s n) :
    ∃ x, ∀ n : ℕ, x - a n ∈ U s n := by
  choose b hb he using fun n => mem_fil.mp (h n)
  obtain ⟨d,hd⟩ := approx (a 0) s
  let f (n : ℕ) := d + ∑ i ∈ Finset.range n, b i
  have hf (n) : f (n+1) - f n = b n := by simp [f, Finset.sum_range_succ]
  have ha (n) : eval s (a n) = eval s (of (f n)) := by
    induction n with
    | zero => simpa [f] using sub_mem_ideal.mp hd
    | succ n ih =>
      specialize he n
      rw [sub_mem_ideal, map_sub, ih, ← hf, map_sub, map_sub] at he
      exact sub_left_inj.mp he
  obtain ⟨y,hy⟩ := complete_aux f (fun n => by rw [hf]; exact hb n)
  exact ⟨of y, fun n => ⟨_, hy n, by rw [map_sub, ha, map_sub, map_sub]⟩⟩

public theorem complete_fil_at (s : ℝ) (a : ℕ → D)
    (h : ∀ i, ∀ᶠ n in atTop, a (n+1) - a n ∈ U s i) :
    ∃ x, ∀ i, ∀ᶠ n in atTop, x - a n ∈ U s i := by
  have haux (i : ℕ) : ∃ x, ∀ᶠ n in atTop, a n - x ∈ U s i := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 (h i)
    refine ⟨a m, eventually_atTop.2 ⟨m, fun n hn => ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => rw [sub_self]; exact AddSubgroup.zero_mem _
    | succ n hn ih =>
      simpa using (U s i).add_mem (hm n hn) ih
  choose b hb using haux
  have hc (i : ℕ) : b (i+1) - b i ∈ U s i := by
    obtain ⟨n,hni,hnj⟩ := ((hb i).and (hb (i+1))).exists
    simpa using (U s i).sub_mem hni (fil_anti le_rfl (by omega) hnj)
  obtain ⟨x,hx⟩ := complete_step s b hc
  refine ⟨x, fun i => ?_⟩
  filter_upwards [hb i.toNat] with n hn
  apply fil_anti le_rfl (Int.self_le_toNat i)
  simpa using (U s i.toNat).sub_mem (hx i.toNat) hn

public theorem complete_fil (a : ℕ → D)
    (h : ∀ s i, ∀ᶠ n in atTop, a (n+1) - a n ∈ U s i) :
    ∃ x, ∀ s i, ∀ᶠ n in atTop, x - a n ∈ U s i := by
  choose b hb using fun s => complete_fil_at s a (h s)
  have hc {s t} (hst : s ≤ t) : b t - b s ∈ ideal p R s := by
    apply ideal_of_fil
    intro i
    obtain ⟨n,hns,hnt⟩ := ((hb s i).and (hb t i)).exists
    simpa using (U s i).sub_mem (fil_anti hst le_rfl hnt) hns
  obtain ⟨x,hx⟩ := complete b hc
  refine ⟨x, fun s i => ?_⟩
  filter_upwards [hb s i] with n hn
  simpa using (U s i).add_mem (ideal_le_fil (hx s) i) hn

end

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "L" => Laurent p (unitBall K)
local notation "k" => Laurent p (resField K)
local notation "R" => Frame p K
local notation "U" => fil p K
variable {s : ℝ} {x : Frame p K} {i : ℤ}

public lemma red_fil (hs : 0 < s) (hx : x ∈ U s i) : (red p K x).Fil i := by
  obtain ⟨a,ha,he⟩ := mem_fil.mp hx
  have := red_eq_zero hs he
  rw [map_sub, sub_eq_zero, red_of] at this
  rw [this]
  exact ha.map _

public lemma fil_small_of_red (h : (red p K x).Fil i) : ∃ s > 0, x ∈ U s i := by
  obtain ⟨a,ha⟩ := approx x 1
  have he := red_eq_zero zero_lt_one ha
  rw [map_sub, sub_eq_zero, red_of] at he
  rw [he] at h
  have hd (j : ℤ) (hj : j < i) : ‖a.digit j‖ < 1 := by
    rw [← unitBall.residue_eq_zero, ← Laurent.digit_map]
    exact h j hj
  obtain ⟨n,hn⟩ := a.exists_fil
  let S := Finset.Ico (min n (i-1)) i
  have hS : S.Nonempty := ⟨i-1, Finset.mem_Ico.mpr ⟨min_le_right .., by omega⟩⟩
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun l => ‖a.digit l‖) hS
  obtain ⟨r,hlo,hhi⟩ := exists_between (hd j (Finset.mem_Ico.mp hj).2)
  obtain ⟨s,rfl⟩ := exists_pRad_eq p ((norm_nonneg _).trans_lt hlo)
  rw [← pRad_zero (p := p), pRad_lt_pRad] at hhi
  obtain ⟨b,hb⟩ := Laurent.exists_digit (p := p)
    (fun l => if l < i then a.digit l else 0) ⟨n, fun l hl => by simp [hn l hl]⟩
  have hb' : b ∈ Laurent.bracket p K s := by
    rw [Laurent.mem_bracket]
    intro l
    rw [hb]
    split
    · next hl =>
        by_cases hl' : l < n
        · rw [hn l hl']
          exact deep_zero ..
        exact (hmax l (Finset.mem_Ico.mpr ⟨by omega,hl⟩)).trans hlo.le
    · exact deep_zero ..

  refine ⟨min s 1, lt_min hhi zero_lt_one, mem_fil.mpr ⟨a-b, ?_, ?_⟩⟩
  · exact Laurent.fil_sub_iff.mpr fun l hl => by rw [hb, ite_eq_left hl]
  · rw [map_sub, ← sub_add]
    exact Ideal.add_mem _ (ideal_anti (min_le_right ..) ha)
      (ideal_anti (min_le_left ..) (of_mem_ideal.mpr hb'))

end OAI.NumberTheory.Langlands.Witt.Frame
