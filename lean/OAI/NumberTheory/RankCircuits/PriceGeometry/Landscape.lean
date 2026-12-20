module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Controls

/-!
# Landscape interpolation near nominal segments

A form allowing first-order log-size growth. Used both for metric geometry
and for asymptotic archimedean Config prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot
open scoped Classical

variable {J : Type} {t : ℝ} {length h : J → ℝ}

def Drift (t : ℝ) (length h : J → ℝ) (bias : Grid J → ℝ) : Prop :=
  ∀ z j i, bias z = bias (Function.update z j i) +
    (coord t (z j) - coord t i) * (length j * h j)

lemma Drift.zero (t : ℝ) (length : J → ℝ) : Drift t length 0 0 := by
  simp [Drift]

private lemma Drift.shave_eq {bias : Grid J → ℝ} (hb : Drift t length h bias)
    {m : ℝ} (hm : 0 ≤ m) (f : Grid J → ℝ) (j : J) (c : ℝ) (i : Knot) :
    shave t (fun z => m * (bias z + f z)) j (length j * (m*h j) + m*c) i =
      fun z => m * (bias z + shave t f j c i z) := by
  funext z
  unfold shave
  rw [← min_add_add_left, mul_min_of_nonneg _ _ hm]
  congr 1
  rw [hb z j i]
  ring

private def Proof (t : ℝ) (length : J → ℝ) (b : ℝ) (f : Grid J → ℝ) : Prop :=
  ∃ N : ℝ, 0 ≤ N ∧ ∀ m : ℝ, 1 ≤ m → ∀ C : ℝ, 0 ≤ C →
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {S K : Type} [Fintype S] [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
        (p : QPrice S v na k) (site : J → Knot → S)
        (η : ℝ) (h : J → ℝ) (bias : Grid J → ℝ), 0 ≤ η →
        (∀ j, Near p.dist (site j) t (length j) (h j) η) →
        Drift t length h bias →
        Controls p site (fun j => m * (C + |h j|))
          (fun z => m * (bias z + f z))
          (m * (bias (fun _ => M) + b) + N * toll p + D * η)

private lemma near_mul {S : Type} {d : S → S → ℝ} {site : Knot → S}
    {ℓ x η m : ℝ} (hn : Near d site t ℓ x η) (hm : 1 ≤ m) :
    Near d site t ℓ (m*x) (m*η) := by
  intro i j
  have m0 := zero_le_one.trans hm
  rw [abs_mul m,abs_of_nonneg m0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn i j) m0)
  rw [mul_left_comm m, mul_add m, mul_one]
  gcongr

variable {b : ℝ} {f : Grid J → ℝ}

private lemma proof_start (hf : f (fun _ => M) < b) : Proof t length b f := by
  refine ⟨0, le_rfl, fun m hm _ _ => ⟨0, le_rfl, ?_⟩⟩
  intro S K _ _ v na k p site η h bias _ _ _ A _ _ N _ T r hT
  refine (hT _).trans (WithBot.coe_le_coe.mpr ?_)
  simp only [zero_mul, add_zero]
  have := zero_le_one.trans hm
  gcongr

private lemma proof_step (ht : t ∈ Set.Icc 0 1) (hl : ∀ j, 0 ≤ length j)
    {j : J} {c : ℝ}
    (hL : Proof t length b (shave t f j c L))
    (hR : Proof t length b (shave t f j c R)) :
    Proof t length b f := by
  obtain ⟨NL,nL,hL⟩ := hL
  obtain ⟨NR,nR,hR⟩ := hR
  refine ⟨max NL NR + 1, by positivity, ?_⟩
  intro m hm C hc
  obtain ⟨DL,dL,hL⟩ := hL m hm C hc
  obtain ⟨DR,dR,hR⟩ := hR m hm C hc
  have m0 := zero_le_one.trans hm
  obtain ⟨D,dd,hd⟩ := splice ht (hl j) (mul_nonneg m0 hc) (m*c)
  refine ⟨max DL DR + D*m, by positivity, ?_⟩
  intro S K _ _ v na k p site η h bias hη hn hb
  have toll0 := toll_nonneg p
  rw [show m * (bias (fun _ => M) + b) + (max NL NR + 1) * toll p +
          (max DL DR + D*m) * η =
        (m * (bias (fun _ => M) + b) + max NL NR * toll p + max DL DR * η)
          + D * (m*η) + toll p by ring]
  apply Controls.split (t:=t) (s:=length j * (m*h j) + m*c) (j:=j)
  · rw [hb.shave_eq m0]
    exact Controls.mono (hL p site η h bias hη hn hb) (by gcongr <;> exact le_max_left ..)
  · rw [hb.shave_eq m0]
    exact Controls.mono (hR p site η h bias hη hn hb) (by gcongr <;> exact le_max_right ..)
  · intro X _ _ hx
    exact hd p (near_mul (hn j) hm)
      (by rwa [abs_mul, abs_of_nonneg m0, ← mul_add])

private lemma lift_vol {S X : Type} [Finite X] [Nonempty X] (N : Layout J X) (j : J) (n : ℕ) :
    vol (((N.pow n).map (Sum.inl : J → J ⊕ S)).Leg (.inl j)) ≤ n * vol (N.Leg j) := by
  refine le_trans (leg_vol_le _ _ (fun x i => N.coord j (x i)) ?_) ?_
  · intro x y e l el
    have : l = j := Sum.inl.inj el
    subst l
    exact fun i => (N.coord_eq_iff ..).mp (congrFun e i)
  · simp [vol, Nat.card_fun, log_pow]

section power
variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k) (site : J → Knot → S)
  [Finite X] [Nonempty X]

private lemma lift_amplify {n : ℕ} (hn : 0 < n) {cap : J → ℝ}
    (hh : Controls p site (fun j => n * cap j) (fun z => n * f z) (n * b))
    (N : Layout J X) (T : X → K)
    (hcap : ∀ j, vol (N.Leg j) ≤ cap j)
    (hf : ∀ z, p.val (N.map (place site z)) T ≤ ↑(f z)) :
    p.val (N.map (place site (fun _ => M))) T ≤ ↑b := by
  have e (z) : (((N.pow n).map Sum.inl).map (sched site z)) =
      (N.map (place site z)).pow n := by
    rw [← Layout.map_comp, Layout.pow, Layout.map_pi]
    rfl
  have aux := hh ((N.pow n).map Sum.inl)
    (fun j => (lift_vol N j n).trans (mul_le_mul_of_nonneg_left (hcap j) (by positivity)))
    (tpow T n) 0 (by
      intro z
      dsimp only
      rw [e, p.val_tpow, zero_add, ← nsmul_eq_mul, WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (hf z) n)
  rw [e, p.val_tpow, zero_add] at aux
  revert aux
  generalize p.val _ T = x
  induction x
  · exact fun _ => bot_le
  rw [← WithBot.coe_nsmul, nsmul_eq_mul, WithBot.coe_le_coe, WithBot.coe_le_coe]
  exact fun h => le_of_mul_le_mul_right (by rwa [mul_comm _ (n:ℝ), mul_comm b]) (by positivity)

end power

/-- Joint interpolation, with compensation for drift terms.

* A fixed-length knot interval per leg; we need sites for the left/right
  endpoints and t-interpolant.
* QPrice wire distances differ slightly from exact within-interval
  distances. On each interval this error times (1+|slope|) is small.
* Cap log leg sizes at |slope| + C.
* Subtract the drift (slope times interval coordinate, summed over
  intervals), and arbitrary constant offset.

If these adjusted prices are bounded above by the input profile
on all grid placements, then actual central adjusted price
is bounded above by the interpolation of its diagonal endpoint
bounds, plus ε. (Here fused into a strict target b.)
-/
lemma landscape [Fintype J] (ht : t ∈ Set.Ioo 0 1) (hl : ∀ j, 0 ≤ length j)
    (hf : (1-t) * f (fun _ => L) + t * f (fun _ => R) < b) {C : ℝ} (hc : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧
    ∀ {S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
      (p : QPrice S v na k) (site : J → Knot → S) (a : S),
    p.dist a a ≤ C → (∀ j i, p.dist a (site j i) ≤ C) →
    ∀ (h : J → ℝ), (∀ j, Near p.dist (site j) t (length j) (h j) η) →
    ∀ (bias : Grid J → ℝ), Drift t length h bias →
    ∀ [Finite X] [Nonempty X] (N : Layout J X) (T : X → K),
      (∀ j, vol (N.Leg j) ≤ C + |h j|) →
      (∀ z, p.val (N.map (place site z)) T ≤ ↑(bias z + f z)) →
      p.val (N.map (place site (fun _ => M))) T ≤ ↑(bias (fun _ => M) + b) := by
  obtain ⟨b',hf',hb'⟩ := exists_between hf
  obtain ⟨A,hA,hP⟩ := bootstrap ht (Proof t length b')
    (fun _ => proof_start)
    (fun _ _ _ => proof_step ⟨ht.1.le,ht.2.le⟩ hl)
    f hf'
  let S' := Option (J × Knot)
  let T₀ := (C + ∑ _ : S', C) * log 2
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((A*T₀ + 1) / (b-b')))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hb')] at hn
  have hn' : 0 < n := by exact_mod_cast hn.1
  obtain ⟨D,hD,hB⟩ := hP n (by exact_mod_cast hn') C hc
  obtain ⟨η,hη,hD'⟩ : ∃ η : ℝ, 0 < η ∧ D*η ≤ 1 :=
    ⟨1/(D+1), by positivity, by rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]; linarith⟩
  refine ⟨η,hη, ?_⟩
  intro S K X _ v na k p site a ha hsite h hnear bias hb _ _ N T hcap hp
  let g : S' → S := fun x => Option.elim x a (fun z => site z.1 z.2)
  let q := p.pull g
  let site' (j : J) (i : Knot) : S' := some (j,i)
  have htoll : toll q ≤ T₀ := by
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
    have hd (x) : q.dist none x ≤ C := by
      rw [show q = p.pull g from rfl, QPrice.pull_dist]
      cases x
      · exact ha
      · exact hsite _ _
    exact (q.width_le_star none _).trans (add_le_add (hd _) (Finset.sum_le_sum (fun _ _ => hd _)))
  have eq (z) : p.val (N.map (place site z)) T = q.val (N.map (place site' z)) T := by
    unfold q; rw [QPrice.pull_val, ← Layout.map_comp]; rfl
  simp_rw [eq] at hp ⊢
  refine lift_amplify q site' hn' ?_ N T hcap hp
  refine Controls.mono (hB q site' η h bias hη.le ?_ hb) ?_
  · intro j i l
    rw [show q = p.pull g from rfl, QPrice.pull_dist]
    exact hnear j i l
  · linarith only [hn.2,hD',mul_le_mul_of_nonneg_left htoll hA]

end OAI.NumberTheory.RankCircuits.Geo
