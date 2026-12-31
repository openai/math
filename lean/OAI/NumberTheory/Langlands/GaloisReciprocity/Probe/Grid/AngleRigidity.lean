module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.GammaGap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid.Urn

/-!
# Recovering angles by grid equilibrium

We need the equilibrium inequality for half-integral angles; the strict
midpoint case suffices between nodes. Together with the strict penalty
for imaginary part this first forces an actual angular profile onto the
reference grid. Then use the discrete strict negative type test
`pair_rigid`, directly instead of the infinitesimal variation in the
manuscript: double an actual representation, add padding, and compare
to the reference of its nominal profile. Choose the padding so the
actual and nominal profiles *jointly* are at equilibrium.

This file formalizes these steps on abstract test profiles over one oriented
complex place, assuming the exact sharp angular comparison at a single
coefficient identification (so no D-averaging).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid

/-- Paired gap of a complex weight, in local parameter encoding. -/
def angleGap (z : ℤ × ℂ) : ℝ :=
  gapPair (((z.1.natAbs : ℂ)/2) + z.2)

/-- Integral node, as a complex weight. -/
def node (a : ℤ) : ℤ × ℂ := (2*a,0)

lemma angleGap_node (a : ℤ) : angleGap (node a) = entry a := by
  unfold angleGap node
  dsimp
  rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, Nat.cast_mul, Nat.cast_ofNat,
    add_zero, mul_div_cancel_left₀ _ (by norm_num), gapPair_nat]
  rfl

lemma angleGap_nodes (a b : ℤ) : angleGap (node a - node b) = entry (a-b) := by
  rw [show node a - node b = node (a-b) by simp [node, mul_sub]]
  exact angleGap_node _

lemma angleGap_im {z : ℤ × ℂ} (hz : z.2.re = 0) (hne : z.2 ≠ 0) :
    angleGap (z.1,0) < angleGap z := by
  have hnim : z.2.im ≠ 0 := fun h => hne (Complex.ext hz h)
  let w := (z.1.natAbs : ℂ) / 2 + z.2
  have hr : w.re = z.1.natAbs / 2 := by simp [w, hz]
  have h := gapPair_re_lt (z := w) (by rw [hr]; positivity) (by simpa [w])
  rw [hr] at h
  push_cast at h
  simpa [angleGap, w] using h

lemma angleGap_half (a b : ℤ) :
    angleGap (node a - node b) + angleGap (node (a+1) - node b) <
      2 * angleGap ((2*a+1,0) - node b) := by
  have e : (2*a+1-2*b).natAbs = (a-b).natAbs + (a+1-b).natAbs := by omega
  have hne : (a-b).natAbs ≠ (a+1-b).natAbs := by omega
  have h := gapPair_mid (Nat.cast_nonneg (a-b).natAbs)
    (Nat.cast_nonneg (a+1-b).natAbs) (by exact_mod_cast hne)
  push_cast at h
  rw [gapPair_nat, gapPair_nat] at h
  rw [angleGap_nodes, angleGap_nodes]
  simpa [angleGap, node, entry, e] using h

/-- Total potential from equilibrium urn. -/
def urnPotential (h : ℕ) (z : ℤ × ℂ) : ℝ :=
  tally (urn h) (fun a => angleGap (z - node a))

def level (h : ℕ) : ℝ := (urn h).card * rate (2*h) true

variable {h : ℕ} {a : ℤ}

lemma Has.level (ha : Has h a) : urnPotential h (node a) = level h := by
  simpa only [urnPotential, angleGap_nodes, Grid.level] using ha.tally_urn

private lemma urn_lt {f g : ℤ → ℝ} (hfg : ∀ b, Has h b → f b < g b) :
    tally (urn h) f < tally (urn h) g := by
  by_contra! hn
  have e := eq_of_tally_le (fun b hb => (hfg b ((mem_urn h).mp hb)).le)
    hn ((mem_urn h).mpr (has_zero h))
  exact (hfg _ (has_zero h)).ne e

private lemma entry_lt {u v : ℤ} (hlt : u.natAbs < v.natAbs) : entry u < entry v := by
  rw [entry, entry, ← gapPair_nat, ← gapPair_nat]
  have h := gapPair_lt (Nat.cast_nonneg u.natAbs) (Nat.cast_lt.mpr hlt)
  push_cast at h
  exact h

lemma urnPotential_outside (ha : ¬ Has h a) : level h < urnPotential h (node a) := by
  have ex : ∃ b, Has h b ∧ ∀ c, Has h c → (b-c).natAbs < (a-c).natAbs := by
    unfold Has at *
    by_cases hb : a < -(h : ℤ)
    · exact ⟨-(h : ℤ), by omega, fun c hc => by omega⟩
    · exact ⟨h, by omega, fun c hc => by omega⟩
  obtain ⟨b,hb,e⟩ := ex
  rw [← hb.level]
  apply urn_lt
  intro c hc
  rw [angleGap_nodes, angleGap_nodes]
  exact entry_lt (e c hc)

lemma urnPotential_int (h : ℕ) (a : ℤ) : level h ≤ urnPotential h (node a) := by
  by_cases ha : Has h a
  · exact ha.level.ge
  · exact (urnPotential_outside ha).le

lemma urnPotential_half (h : ℕ) (a : ℤ) : level h < urnPotential h (2*a+1,0) := by
  have ht : urnPotential h (node a) + urnPotential h (node (a+1)) <
      2 * urnPotential h (2*a+1,0) := by
    unfold urnPotential
    rw [← tally_add, ← tally_mul_left]
    exact urn_lt (fun b _ => angleGap_half ..)
  linarith [urnPotential_int h a, urnPotential_int h (a+1)]

lemma urnPotential_zero_cases (h : ℕ) (i : ℤ) :
    (∃ a, Has h a ∧ i = 2*a) ∨ level h < urnPotential h (i,0) := by
  obtain ⟨a,he⟩ : ∃ a : ℤ, i = 2*a ∨ i = 2*a+1 := ⟨i/2, by omega⟩
  rcases he with rfl | rfl
  · by_cases ha : Has h a
    · exact .inl ⟨a,ha,rfl⟩
    · exact .inr (urnPotential_outside ha)
  · exact .inr (urnPotential_half ..)

/-- Potential strictly exceeds the equilibrium level except at actual nodes. -/
lemma urnPotential_cases (h : ℕ) {z : ℤ × ℂ} (hz : z.2.re = 0) :
    (∃ a, Has h a ∧ z = node a) ∨ level h < urnPotential h z := by
  rcases z with ⟨i,t⟩
  change t.re = 0 at hz
  have he := urnPotential_zero_cases h i
  by_cases ht : t = 0
  · subst t
    simpa [node] using he
  · have he' : level h ≤ urnPotential h (i,0) := by
      rcases he with ⟨a,ha,rfl⟩ | he
      · exact ha.level.ge
      · exact he.le
    refine .inr (he'.trans_lt (urn_lt (fun b _ => ?_)))
    change angleGap (i-2*b,0-0) < angleGap (i-2*b,t-0)
    rw [sub_zero, sub_zero]
    exact angleGap_im (z := (i-2*b,t)) hz ht

lemma level_le (h : ℕ) {z : ℤ × ℂ} (hz : z.2.re = 0) :
    level h ≤ urnPotential h z := by
  rcases urnPotential_cases h hz with ⟨a,ha,rfl⟩|h
  · exact ha.level.ge
  · exact h.le

/-! ## Rigidity by comparison with reference labels -/

def angleCost (A B : Multiset (ℤ × ℂ)) : ℝ :=
  tally A (fun z => tally B (fun w => angleGap (z-w)))

lemma angleCost_nodes (m n : Multiset ℤ) :
    angleCost (m.map node) (n.map node) = interaction m n := by
  simp only [angleCost, tally_map, angleGap_nodes, interaction]

lemma angleCost_urn (A : Multiset (ℤ × ℂ)) (h r : ℕ) :
    angleCost A ((r • urn h).map node) = r * tally A (urnPotential h) := by
  rw [angleCost, ← tally_mul_left]
  refine tally_congr (fun z _ => ?_)
  rw [tally_map, tally_nsmul, nsmul_eq_mul, urnPotential]

/-- `Sat m A`: nominal labels m and actual angular profile A. -/
structure AngleTests (Sat : Multiset ℤ → Multiset (ℤ × ℂ) → Prop) : Prop where
  card {m A} : Sat m A → A.card = m.card
  pure {m A} : Sat m A → ∀ z ∈ A, z.2.re = 0
  zero : Sat 0 0
  add {m A n B} : Sat m A → Sat n B → Sat (m+n) (A+B)
  ref a : Sat {a} {node a}
  compare {m A B h} : Sat m A → Sat m B → Fits h m →
    angleCost A B ≤ (A.card : ℝ) * B.card * rate (2*h) true

namespace AngleTests

variable {Sat : Multiset ℤ → Multiset (ℤ × ℂ) → Prop} (T : AngleTests Sat)
variable {m : Multiset ℤ} {A : Multiset (ℤ × ℂ)}
include T

lemma reference (m : Multiset ℤ) : Sat m (m.map node) := by
  induction m using Multiset.induction with
  | empty => simpa using T.zero
  | @cons a m ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton]
    exact T.add (T.ref _) ih

lemma locate_at_urn {r : ℕ} (hr : 0 < r) (hm : Sat (r • urn h) A)
    {z} (hz : z ∈ A) : ∃ a, Has h a ∧ z = node a := by
  have hc := T.compare hm (T.reference _) ((fits_urn h).nsmul r)
  rw [angleCost_urn, Multiset.card_map, Multiset.card_nsmul, Nat.cast_mul] at hc
  have hs : tally A (urnPotential h) ≤ tally A (fun _ => level h) := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < r)).mp
    rw [tally_const, nsmul_eq_mul, level]
    exact hc.trans_eq (by ring)
  have e := eq_of_tally_le (fun z hz => level_le h (T.pure hm z hz)) hs hz
  exact (urnPotential_cases h (T.pure hm z hz)).resolve_right (not_lt.mpr e.ge)

lemma locate (hm : Sat m A) (hfit : Fits h m) :
    ∃ n, Fits h n ∧ A = n.map node := by
  obtain ⟨r,p,hr,e,-⟩ := hfit.pad
  have hp := T.add hm (T.reference p)
  rw [e] at hp
  let f (z : ℤ × ℂ) := z.1 / 2
  have spec (z) (hz : z ∈ A) : Has h (f z) ∧ node (f z) = z := by
    obtain ⟨a,ha,rfl⟩ := T.locate_at_urn hr hp (Multiset.mem_add.mpr (.inl hz))
    have : f (node a) = a := by change (2*a)/2 = a; omega
    rw [this]
    exact ⟨ha,rfl⟩
  refine ⟨A.map f, ?_, ?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
    exact (spec z hz).1
  · rw [Multiset.map_map]
    exact (Multiset.map_id A).symm.trans (Multiset.map_congr rfl (fun z hz => (spec z hz).2.symm))

/-- Actual angles match the nominal labels. -/
lemma rigid (hm : Sat m A) : A = m.map node := by
  obtain ⟨h,hfit⟩ := exists_fits m
  obtain ⟨n,hn,rfl⟩ := T.locate hm hfit
  obtain ⟨r,p,-,e,hp⟩ := (hfit.add hn).pad
  have hx : Sat (m+m+p) ((n+n+p).map node) := by
    rw [Multiset.map_add, Multiset.map_add]
    exact T.add (T.add hm hm) (T.reference p)
  have ic := T.compare hx (T.reference _) ((hfit.add hfit).add hp)
  rw [angleCost_nodes, Multiset.card_map, Multiset.card_map] at ic
  have hc := T.card hx
  rw [Multiset.card_map] at hc
  have he : n+n+p + (m+m+p) = (r+r) • urn h := by
    rw [add_nsmul, ← e]
    ac_rfl
  have d := add_right_cancel (pair_rigid hc he ic)
  have : n = m := Multiset.ext.mpr fun a => by
    have c := congrArg (Multiset.count a) d
    rw [Multiset.count_add, Multiset.count_add] at c
    omega
  rw [this]

end AngleTests
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid
