module

public import OAI.NumberTheory.ShaAV.Seed.Stages
public import OAI.NumberTheory.ShaAV.Seed.Volume.API
public import OAI.NumberTheory.ShaAV.Metric.Height

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Real Module

/-- Fee budget after rounding. -/
@[money_unfold] def limit (u : ParamV) (R : ℝ) := 2 * u.X * R * ell u

variable [NNData] {X : AV} {F K : Amb} {d : X.Defined F} [NumberField K]
variable {u : ParamV} {R C : ℝ} {f : Fin X.g → X → ℂ} {x : X}

abbrev Report (d : X.Defined F) (K : Amb) [NumberField K] (u : ParamV) (C R : ℝ)
    (f : Fin X.g → X → ℂ) :=
  Volume.Report X C (X.auto d).toAction K (ell u) (ell u) (limit u R) f

/-- All but a tiny fraction of the roots are in the orbit of x over K. -/
def Majority (d : X.Defined F) (K : Amb) (u : ParamV)
    (f : Fin X.g → X → ℂ) (x : X) : Prop :=
  (1 - loss u) * (zeros f).ncard ≤ ((X.auto d).orbit K x).ncard

lemma majority_of_degree [NumberField F]
    (hFK : F ≤ K) (hd : u.dim = X.g)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    {c : ℕ} (hc : c ≤ u.Y)
    (hdeg : ∀ (L : Amb) [NumberField L], K ≤ L → X.Rat L x →
      X.e * (ell u - c)^X.g * finrank ℚ K ≤ finrank ℚ L) :
    Majority d K u f x := by
  let L := (X.auto d).field K x
  have : NumberField L := (rep.smooth hx).numberField_field _
  have hle : K ≤ L := (X.auto d).le_field _ _
  have hr : X.Rat L x := (X.auto_defined_of_le d (hFK.trans hle)).mp
    ((rep.smooth hx).defined_field _)
  have hn : X.e * (ell u - c)^X.g ≤ ((X.auto d).orbit K x).ncard :=
    Nat.le_of_mul_le_mul_right
      ((hdeg L hle hr).trans_eq ((rep.smooth hx).finrank_field hFK)) finrank_pos
  unfold Majority
  refine le_trans ?_ (Nat.cast_le.mpr hn)
  rw [rep.card, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    mul_left_comm, ← hd]
  exact mul_le_mul_of_nonneg_left (major_fraction u hc) (by positivity)

lemma Majority.height [X.Standard] [X.Algebraic] [MetricKit]
    (maj : Majority d K u f x)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    (hc : 1 ≤ C) (hc' : C ≤ u.Y) (hr : 1 ≤ R) :
    X.height x ≤ u.X^2 * R := by
  have ho := rep.finite.subset (rep.orbit hx)
  have hav : ((X.auto d).orbit K x).ncard * (ell u * X.height x) ≤
      (zeros f).ncard * (C * (limit u R + ell u + log (ell u))) := by
    refine le_trans ?_ rep.height
    calc
      _ = ∑ y ∈ ho.toFinset, (ell u : ℝ) * X.height y := by
        rw [Set.ncard_eq_toFinset_card _ ho, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨g, -, rfl⟩ := ho.mem_toFinset.mp hy
        exact congrArg ((ell u : ℝ) * ·) ((d g.property).height_act (rep.rat hx)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hy => rep.finite.mem_toFinset.mpr (rep.orbit hx (ho.mem_toFinset.mp hy)))
        (fun _ hy _ => mul_nonneg (by positivity)
          (X.height_nonneg (rep.rat (rep.finite.mem_toFinset.mp hy))))
  have hz := (Set.ncard_pos rep.finite).mpr rep.nonempty
  unfold Majority at maj
  have h0 := X.height_nonneg (rep.rat hx)
  have he : (1 - loss u) * (ell u * X.height x) ≤
      C * (limit u R + ell u + log (ell u)) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hz : (0:ℝ) < (zeros f).ncard)
    rw [← mul_assoc, mul_comm _ (1 - loss u)]
    exact (mul_le_mul_of_nonneg_right maj (by positivity)).trans hav
  have hl : 1/2 ≤ 1 - loss u := by money only
  rw [← mul_assoc] at he
  apply le_of_mul_le_mul_left (he.trans ?_) (by money only)
  have hsum : limit u R + ell u + log (ell u) ≤ 4 * u.X * R * ell u := by
    unfold limit
    have hlog : log (ell u) ≤ ell u := by money only
    have hℓ : (ell u:ℝ) ≤ u.X * R * ell u := by money only [hr]
    linarith only [hlog, hℓ]
  refine (mul_le_mul_of_nonneg_left hsum (by linarith only [hc])).trans ?_
  money only [hc, hc', hr, hl]

omit [NNData] in
lemma log_ell (u : ParamV) : log (ell u) ≤ u.L ^ (1.01 : ℝ) := by
  rw [ell_eq, log_pow]
  money

lemma root_budget [Pads] [NumberField F] {S : Finset Nat.Primes} {p : Nat.Primes}
    (hFK : F ≤ K) (hd : u.dim = X.g) (he : X.e ≤ u.Y)
    (hs : SmallPrimes u S) (hb : StartBudget S u p K)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    (hc : 1 ≤ C) (hc' : C ≤ u.Y) (hr : 1 ≤ R) (hr' : R ≤ u.P)
    (hh : X.height x ≤ u.X^2 * R)
    [NumberField ((X.auto d).field K x)] (hun : Unram ((X.auto d).field K x) p) :
    RootBudget S u p ((X.auto d).field K x) := by
  have hdg := Set.ncard_le_ncard (rep.orbit hx) rep.finite
  rw [rep.card] at hdg
  refine to_root hb hs ((X.auto d).le_field _ _)
    (((rep.smooth hx).finrank_field hFK).trans_le (Nat.mul_le_mul_right _ hdg)) ?_ hun
    ((rep.cost hx).trans ?_)
  · rw [Nat.cast_mul, Nat.cast_pow, ← hd]
    have ep : 0 < (X.e:ℝ) := Nat.cast_pos.mpr X.e_pos
    rw [log_mul ep.ne' (by money only), log_pow]
    grw [log_ell]
    money only [he, ep]
  · have : adelicCost K + limit u R + ell u * X.height x + log (ell u)^2 ≤ u.P^310 := by
      grw [start_cost hb, hh]
      have a : log (ell u)^2 ≤ u.P^305 := by money only
      have b : limit u R ≤ u.P^305 := by money only [hr,hr']
      have c : ell u * (u.X^2 * R) ≤ u.P^305 := by money only [hr,hr']
      grw [a,b,c]
      money only
    refine (mul_le_mul_of_nonneg_left this (by linarith only [hc])).trans ?_
    money only [hc,hc']

lemma Majority.mark (maj : Majority d K u f x)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    (P : X → Prop) {m : ℕ} {r : ℝ}
    (hP : X.e * m^X.g ≤ {y ∈ zeros f | P y}.ncard)
    (hr : 0 ≤ r)
    (hb : (r + loss u) * (ell u : ℝ)^X.g ≤ (m : ℝ)^X.g) :
    r * ((X.auto d).orbit K x).ncard ≤ {y ∈ (X.auto d).orbit K x | P y}.ncard := by
  let A := (X.auto d).orbit K x
  let B := {y ∈ zeros f | P y}
  have sub : B ⊆ zeros f := fun _ hy => hy.1
  have eq : {y ∈ A | P y} = A ∩ B := Set.ext fun y =>
    ⟨fun h => ⟨h.1, rep.orbit hx h.1, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
  rw [eq]
  refine fraction_inter rep.finite (rep.orbit hx) sub hr maj ?_
  refine le_trans ?_ (Nat.cast_le.mpr hP)
  rw [rep.card, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end SAV.Approx
