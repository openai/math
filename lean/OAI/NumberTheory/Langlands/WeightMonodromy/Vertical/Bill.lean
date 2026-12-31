module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Arena

/-!
# Charging density to omitted Frobenius places

Given a set S of sample places, a center t and radius r, we produce a
`Bill`: a common set of exceptional places, to pay for all missed overlaps
when working in the band [t-r,t+r]. We bound the cost by the omitted mass
times a factor; this factor cancels by averaging.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Incidence Season Finset

variable {G L K V W : Type} [Group G] [Group L] [Group K]
  {b : Board G V} {P : Route W L} {d : Deck G L K}
  {n : ℕ} {c t r s y : ℝ} {S : Set V} {e : Finset W}

abbrev Deck.Keys (d : Deck G L K) := Set.range d.key

structure Bill (b : Board G V) (n : ℕ) (P : Route W L)
    (d : Deck G L K) (S : Set V) (t r : ℝ) (e : Finset W) : Prop where
  active : ∀ w ∈ e, w ∈ P.active
  nonneg : 0 ≤ b.missing S t r
  cost : (Nat.card K : ℝ) * ∑ w ∈ e, P.logP w * Real.exp (-P.logP w) * P.n w ≤
    (Nat.card d.Keys : ℝ) * b.missing S t r
  label {w g h} : w ∈ P.active → |P.logP w - t| ≤ r →
    P.frob w (d.lab g) = d.lab h → w ∉ e →
    ∃ v ∈ S, v ∈ b.degreeOne ∧ b.logQ v = P.logP w ∧
      ∃ σ, IsConj (b.frob v) σ ∧ b.congr n (h * g⁻¹) σ

def Billable (b : Board G V) (n : ℕ) (P : Route W L) (d : Deck G L K) : Prop :=
  ∀ S t r, ∃ e, Bill b n P d S t r e

variable [Finite L]

lemma Bill.linked (he : Bill b n P d S t r e)
    (hs : 0 < s) (hc : s + 1 ≤ c) (hy : |y - t| + c ≤ r)
    {g h i j w} (hw : P.Overlap (low d n g) (high d n s y h) i j w) (hn : w ∉ e) :
    b.Linked c n S y (g * d.t (d.tag i)) (h * d.t (d.tag j)) := by
  have hl : |P.logP w - y| ≤ c := by
    obtain ⟨x, hx, hx'⟩ := hw.hit
    obtain ⟨a,b⟩ := Seg.mem_mono ((d.good zero_lt_one).seg_le _) hx
    obtain ⟨p,q⟩ := Seg.mem_mono ((d.good hs).seg_le _) (Seg.mem_shift.mp hx')
    rw [Deck.lo] at a p
    rw [Deck.hi] at b q
    exact abs_le.mpr ⟨by linarith only [a,q,hs,hc], by linarith only [p,b,hc]⟩
  have hd := (abs_sub_le (P.logP w) y t).trans (by linarith only [hl,hy] :
    |P.logP w-y| + |y-t| ≤ r)
  obtain ⟨v,hv,v1,hlog,q⟩ := he.label hw.active hd
    (g := g * d.t (d.tag i)) (h := h * d.t (d.tag j))
    (by rw [d.lab_tag, d.lab_tag]; exact hw.label) hn
  exact ⟨v,hv,v1, hlog.symm ▸ hl, q⟩

lemma Bill.share (he : Bill b n P d S t r e)
    (hp : P.Good) (hs : 0 < s) (y g h) :
    s * (∑ w ∈ e, P.lowShare (low d n g).toSide (high d n s y h).toSide w)
      ≤ Nat.card d.Keys * b.missing S t r := by
  apply le_trans _ he.cost
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun w hw ↦ ?_
  let Q := (low d n g)
  let U := (high d n s y h)
  have z : P.factor Q.toSide U.toSide ≤ 1 :=
    Route.factor_upper hp (d.good zero_lt_one).toGood (d.good hs).toGood
  rw [Route.lowShare, ← mul_assoc, ← mul_assoc]
  rw [mul_assoc _ _ (P.n w)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
    (mul_nonneg (hp.logP_pos _ (he.active w hw)).le (Real.exp_pos _).le) (hp.npos _).le)
  rw [Deck.horiz, div_div_eq_mul_div, mul_div_cancel₀ _ hs.ne']
  exact mul_le_of_le_one_left (by positivity) z

lemma Billable.charged (H : Billable b n P d)
    (hp : P.Good) (hs : 0 < s) (hc : s + 1 ≤ c)
    (hc' : Nat.card d.Keys ≤ s * c) (y g h) :
    Charged b c n P d g s y h := by
  intro S
  obtain ⟨e,he⟩ := H S y c
  refine ⟨e,he.active,?_, fun h ↦ he.linked hs hc (by simp) h⟩
  refine le_of_mul_le_mul_left ?_ hs
  rw [← mul_assoc]
  exact (he.share hp hs y g h).trans (mul_le_mul_of_nonneg_right hc' he.nonneg)


private lemma bins (hs : 0 < s) (hc : s ≤ c)
    {ε δ : ℝ} (he : 0 < ε) (hd : δ ∈ Set.Icc (0:ℝ) 1) (hr : 3*c + 3*c/ε ≤ r) (hy : y+r ≤ t) :
    ∃ (m k : ℕ), 0 < m ∧ δ * (2*r) ≤ m * (δ + ε) * s ∧
      ∀ i : Fin m, |y + (k + (i.val:ℝ)) * s - t| + c ≤ r := by
  let m := ⌊(2 * (r-c)) / s⌋₊
  let k := ⌈(t-r+c-y)/s⌉₊
  have hc' : 0 < c := hs.trans_le hc
  have hr' : 3*c ≤ r := by
    have : 0 < 3*c/ε := by positivity
    linarith
  have hm : 2*(r-c) < (m + (1:ℝ)) * s :=
    (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  have hm' : 2*r-3*c ≤ m*s := by linarith
  have hm'' : 0 < m := by
    have : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : (0:ℝ) < m*s) hs.le
    exact_mod_cast this
  refine ⟨m,k,hm'',?_,fun i ↦ ?_⟩
  · have me : 3*c/ε ≤ m*s := by linarith
    rw [div_le_iff₀ he] at me
    have d3 : δ * (3*c) ≤ 3*c := mul_le_of_le_one_left (by positivity) hd.2
    linarith only [mul_le_mul_of_nonneg_left hm' hd.1, d3, me]
  · rw [← le_sub_iff_add_le, abs_le]
    constructor
    · have hk : t-r+c-y ≤ k*s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
      linarith only [hk, show 0 ≤ (i.val:ℝ) * s by positivity]
    · have ki : (k:ℝ)-1 ≤ (t-r+c-y)/s :=
        (sub_le_iff_le_add).mpr (Nat.ceil_lt_add_one (div_nonneg (by linarith) hs.le)).le
      have hf : (m:ℝ) ≤ (2*(r-c))/s := Nat.floor_le (div_nonneg (by linarith) hs.le)
      have i1 : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
      rw [le_div_iff₀ hs] at ki hf
      linarith only [ki, (mul_le_mul_of_nonneg_right i1 hs.le).trans hf]

lemma Bill.select (H : Bill b n P d S t r e)
    (hs : 0 < s) (hc : s ≤ c)
    {ε δ : ℝ} (he : 0 < ε) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (hr : 3*c + 3*c/ε ≤ r) (hy : y+r ≤ t)
    (hm : b.missing S t r ≤ δ * (2*r))
    (vol : P.vol = 1)
    (hp : ∀ z, |z-t| + c ≤ r → ∀ g h, P.Open (low d n g) (high d n s z h))
    {I : Type} [Fintype I] (f : I → G) :
    ∃ (j : ℕ) (h : G), |y + j*s - t| + c ≤ r ∧
      ∑ i, P.fee (low d n (f i)) (high d n s (y+j*s) h) e ≤
        Fintype.card I * (δ + ε) := by
  classical
  obtain ⟨m,k,m0,ma,hz⟩ := bins hs hc he hd hr hy
  let : Nonempty (Fin m) := ⟨⟨0,m0⟩⟩
  let : Finite K := Finite.of_surjective _ d.onto
  let : Fintype d.Keys := Fintype.ofFinite _
  let z (i : Fin m) := y + (k+(i.val:ℝ))*s
  let lift (i : d.Keys) := i.property.choose
  let I' := Fin m × d.Keys
  let U (i : I') := high d n s (z i.1) (lift i.2)
  have key {i : I'} {l} (hl : l ∈ (U i).S) : d.base l = i.2.val :=
    (d.mem_fiber.mp hl).trans i.2.property.choose_spec
  let i₀ : I' := Classical.ofNonempty
  have sum_one (g : G) :
      ∑ i, P.fee (low d n g) (U i) e ≤ ∑ _i : I', (δ + ε) := by
    have ho (i : I') : P.Open (low d n g) (U i) := hp _ (hz i.1) g _
    refine (Route.pack ho ?_ i₀ (fun i ↦ by simp [U, high]) H.active).trans ?_
    · rintro i j ⟨x,⟨xi,xi'⟩,⟨xj,xj'⟩⟩ l li lj
      refine Prod.ext (Fin.ext ?_) (Subtype.ext ((key li).symm.trans (key lj)))
      rw [Deck.lo] at xi xj
      rw [Deck.hi] at xi' xj'
      dsimp only [z] at xi xj xi' xj'
      apply le_antisymm
      · by_contra! h
        have hx : (j.1.val:ℝ)+1 ≤ i.1.val := by exact_mod_cast h
        linarith only [mul_le_mul_of_nonneg_right hx hs.le, xi', xj]
      · by_contra! h
        have hx : (i.1.val:ℝ)+1 ≤ j.1.val := by exact_mod_cast h
        linarith only [mul_le_mul_of_nonneg_right hx hs.le, xi, xj']
    · rw [vol, one_mul]
      apply le_of_mul_le_mul_left _ hs
      refine (H.share (ho i₀).toGood hs (z i₀.1) g (lift i₀.2)).trans ?_
      refine (mul_le_mul_of_nonneg_left (hm.trans ma) (Nat.cast_nonneg _)).trans ?_
      apply le_of_eq
      simp only [sum_const, card_univ, nsmul_eq_mul, I', Fintype.card_prod,
        Fintype.card_fin, Nat.card_eq_fintype_card, Nat.cast_mul]
      ring
  have sum_all : ∑ i : I', ∑ j, P.fee (low d n (f j)) (U i) e ≤
      ∑ _i : I', ∑ _j : I, (δ+ε) := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_le_sum fun j _ ↦ sum_one _
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty sum_all
  refine ⟨k+i.1.val,lift i.2,?_⟩
  rw [Nat.cast_add]
  simp only [sum_const, card_univ, nsmul_eq_mul] at hi
  exact ⟨hz i.1, hi⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
