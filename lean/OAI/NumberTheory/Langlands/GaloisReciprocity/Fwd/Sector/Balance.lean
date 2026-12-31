module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Paint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Amplify
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Residual
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker

/-!
# Layer quotas by balance

If we split into layers with budgets for ordinary lens law,
slot fees, offer errors & fees, then layer quotas follow.
For probe efficiency, a lower bound on fees lets us use
Markov on the **residual**.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections
open scoped Ac ComplexConjugate

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {s : Signal}
  {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}
  {w : Paint r Trial} {q : Probe L} {t : SlotTape R L Trial} {I : A → t.base.Cut}
  {B C : Box L} {U : Set Nat.Primes} {p : Nat.Primes} {j : ℤ} {d : ℝ}

structure Balance (P : PrimePlaces R) (U : Set Nat.Primes) (w : Paint r Trial)
    (t : SlotTape R L Trial) (g : Layer A → SlotTape R L Trial) : Prop where
  valid (l) : (g l).Valid P U (w.law l)
  width (l) : (g l).width = t.width
  lens {p : Nat.Primes} {j : ℤ} {B C : Box L} {d : ℝ} : t.Reads U p j B C d → ∀ {E}, MeasurableSet E →
    r.Budget (fun l => ((g l).lensPair P p d B C).law.real E)
      ((t.lensPair P p d B C).law.real E)
  paid {B : Box L} : B.mass < t.width → ∀ {x}, Paid t.base (t.slot B) x →
    ∃ c, r.Budget c x ∧ ∀ l, Paid (g l).base ((g l).slot B) ((g l).mult * c l)
  offer {B : Box L} : B.mass < t.width →
    ∀ {u}, MeasurableSet u → ∀ {e x}, t.Offer B u e x →
      ∃ f c, r.Budget f e ∧ r.Budget c x ∧
        ∀ l, (g l).Offer B u ((g l).mult * f l) ((g l).mult * c l)


namespace Balance

variable {g g' : Layer A → SlotTape R L Trial} (h : Balance P U w t g)
include h

theorem reads (l) :
    (g l).Reads U p j B C d ↔ t.Reads U p j B C d := by
  constructor <;> intro z <;>
    exact ⟨z.toLens,z.mem,by simpa [h.width] using z.src,by simpa [h.width] using z.tgt⟩

theorem amplified {m : Layer A → ℝ}
    (v : ∀ l, (g' l).Valid P U (w.law l)) (b : ∀ l, (g' l).width = t.width)
    (mul : ∀ l, (g' l).mult = m l * (g l).mult)
    (amp : ∀ l, Amplified P U (m l) (g l) (g' l)) :
    Balance P U w t g' where
  valid := v
  width := b
  lens z _ he := (h.lens z he).mono (fun l => by rw [(amp l).lens ((h.reads l).mpr z)]) le_rfl
  paid hb _ hp := by
    obtain ⟨c,k,p⟩ := h.paid hb hp
    refine ⟨c,k,fun l => ?_⟩
    rw [mul,mul_assoc]
    exact (amp l).paid (hb.trans_eq (h.width l).symm) (p l)
  offer hb _ hu _ _ hp := by
    obtain ⟨f,c,e,k,p⟩ := h.offer hb hu hp
    refine ⟨f,c,e,k,fun l => ?_⟩
    rw [mul,mul_assoc,mul_assoc]
    exact (amp l).offer (hb.trans_eq (h.width l).symm) hu (p l)


variable (m : ∀ l, (g l).mult = 1)
    (cheap : t.UniformCheap (w.mass ⊤) q)

private theorem nonneg (l) {V} {d : ℝ} (p : Paid (g l).base V d) : 0 ≤ d := by
  obtain ⟨_,a,b,_,_⟩ := p.adjust (h.valid l).neutral
  exact a.trans b

include m
private theorem both {u} {e d : ℝ} (hb : B.mass < t.width)
    (hu : MeasurableSet u) (z : t.Offer B u e d) :
    ∃ f c, r.Budget f e ∧ r.Budget c d ∧ (∀ l, 0 ≤ f l) ∧ (∀ l, 0 ≤ c l) ∧
      ∀ l, (g l).Offer B u (f l) (c l) := by
  obtain ⟨f,c,k,b,p⟩ := h.offer hb hu z
  simp only [m,one_mul] at p
  refine ⟨f,c,k,b,fun l => ?_,fun l => ?_,p⟩
  · obtain ⟨_,_,g,_⟩ := p l
    exact (rdist_nonneg ..).trans g
  · obtain ⟨_,_,_,g⟩ := p l
    exact h.nonneg l g

include cheap

private theorem scalar (hr : RatBox B) (hb : B.mass < t.width) :
    ∃ M, ∀ n : ℤ, ∃ c : Layer A → ℝ, r.Budget c (M * Real.exp n) ∧
      ∀ l, Paid (g l).base ((g l).slot (B.shift n)) (c l) := by
  obtain ⟨M,p⟩ := cheap.scalar hr hb
  exact ⟨M,fun n => by simpa [m] using h.paid ((mass_shift ..).trans_lt hb) (p n)⟩


omit h m cheap in
private theorem individual {f : Layer A → ℝ} {x} (b : r.Budget f x)
    (nn : ∀ l, 0 ≤ f l) (l) : r.width l * f l ≤ x := by
  obtain ⟨a,p,z⟩ := b
  have ma : Monotone a := by
    intro i j ij
    rcases ij.eq_or_lt with rfl|ij
    · exact le_rfl
    let k : Layer A := ⟨_,_,ij⟩
    have h := mul_nonneg (r.width_pos k).le ((nn k).trans (p k))
    rw [r.width_slope] at h
    exact sub_nonneg.mp h
  exact (mul_le_mul_of_nonneg_left (p l) (r.width_pos l).le).trans (by
    rw [r.width_slope]
    exact (sub_le_sub (ma le_top) (ma bot_le)).trans z)

private theorem fades (l) : (g l).Fades := by
  intro B hr hb ε e
  obtain ⟨M,p⟩ := h.scalar m cheap hr (hb.trans_eq (h.width l))
  have lim : Tendsto (fun n : ℤ => M * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_intCast_atTop_atTop).const_mul M
  filter_upwards [lim.eventually_lt_const (mul_pos (r.width_pos l) e)] with n hn
  obtain ⟨c,k,pc⟩ := p (-n)
  rw [Int.cast_neg] at k pc
  exact (pc l).mono ((mul_le_mul_iff_right₀ (r.width_pos l)).mp
    ((individual k (fun i => h.nonneg i (pc i)) l).trans hn.le))


private theorem marker (hr : RatBox B) (hb : B.mass < t.width)
    {u} (hu : MeasurableSet u) {ε} (e : 0 < ε) :
    ∃ M, ∀ n : ℤ,
      r.Most (fun l => (g l).Offer (B.shift n) u ε (M * Real.exp n)) ε := by
  obtain ⟨C,p⟩ := cheap.marker hr hb hu _ (mul_pos e (half_pos e))
  obtain ⟨M,d⟩ := exists_gt (max 0 (C/(ε/2)))
  obtain ⟨mp,b⟩ := max_lt_iff.mp d
  refine ⟨M,fun n => ?_⟩
  obtain ⟨f,c,a,k,nf,nc,z⟩ := h.both m ((mass_shift ..).trans_lt hb) hu (p n)
  have lo : r.Most (fun l => f l ≤ ε) (ε/2) :=
    a.most e nf (fun _ t => t.le) le_rfl
  have hi : r.Most (fun l => c l ≤ M * Real.exp n) (ε/2) := by
    refine k.most (mul_pos mp (Real.exp_pos _)) nc (fun _ t => t.le) ?_
    rw [mul_right_comm M]
    exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ (half_pos e)).mp b).le (Real.exp_pos _).le
  exact (lo.and hi).mono (fun l both => (z l).mono both.1 both.2) (by linarith)


omit h m cheap in
private theorem exact_bill (w : Paint r Trial) {u} (hu : MeasurableSet u) (x : ℝ) :
    r.Budget (fun l => x * (w.law l).real u) (x * (w.mass ⊤).real u) := by
  refine ⟨fun a => x * (w.mass a).real u, fun l => ?_,by simp [w.mass_bot]⟩
  dsimp only
  rw [w.real _ hu]
  simp [Ruler.slope,mul_div_assoc,← mul_sub]

variable [R.Excess] (pl : P.ValidOn U) (hz : Horizon U) (v : q.Valid)
include pl hz v

open Probe

private theorem residual {u} (hu : MeasurableSet u) {δ} (hd : δ < t.width)
    (l : Layer A) {i : Probe.Index} (thin : q.Thin t.width δ i.1)
    {e d : ℝ} (p : (g l).Offer (q.high i) u e d) :
    (t.width - δ) * q.beta i * (w.law l).real u ≤ d + ((t.width - δ) * scale i) * e := by
  have ht : q.Thin (g l).width δ i.1 := by rwa [h.width]
  have vl := h.valid l
  obtain ⟨V,a,b,c⟩ := p
  have lo := Thin.lower pl hz vl.toRich.toValid (h.fades m cheap l) v (i := i) ht a c
  rw [h.width] at lo
  have z := (abs_le.mp ((abs_rk_sub_le_rdist ..).trans b)).1
  rw [vl.rk_cell (ht.fit (i := i)) hu,m,one_mul] at z
  have pos := mul_pos (sub_pos.mpr hd) (show 0 < scale i from Real.exp_pos _)
  unfold beta
  linarith only [mul_le_mul_of_nonneg_left z pos.le,lo]


private theorem attempt (rank : t.base.rank = t.width)
    {u} (hu : MeasurableSet u) {δ ε} (pb : 0 < δ) (he : 0 < ε) (hd : δ < t.width)
    (small : (t.width + 3) * δ ≤ ε^2)
    {i : Probe.Index} (thin : q.Thin t.width δ i.1)
    (p : t.Efficient (w.mass ⊤) q u δ i) :
    r.Most (fun l => (g l).Efficient (w.law l) q u ε i) ε := by
  unfold SlotTape.Efficient at p
  rw [rank] at p
  obtain ⟨f,c,e,d,nf,_,z⟩ := h.both m thin.fit hu p
  have S : 0 < scale i := Real.exp_pos _
  have B := q.beta_pos i
  have b := sub_pos.mpr hd
  have lo l := h.residual m cheap pl hz v hu hd l thin (z l)
  have bill := (d.add (e.mul (mul_nonneg
    (show 0 ≤ (t.width - δ)+1 from by linarith only [b]) S.le))).add
      (exact_bill w hu (-((t.width - δ)*q.beta i)))
  refine bill.most (mul_pos he B) (fun l => ?_) (fun l lt => ?_) ?_
  · linarith only [lo l, mul_nonneg S.le (nf l)]
  · unfold SlotTape.Efficient
    rw [(h.valid _).rank,m,h.width,one_mul]
    refine (z l).mono ?_ ?_
    · apply (mul_le_mul_iff_right₀ S).mp
      rw [mul_left_comm,← beta]
      linarith only [lo l,lt]

    · linarith only [lt, mul_nonneg S.le (nf l), mul_nonneg (mul_pos b S).le (nf l),
        mul_nonneg (mul_pos pb B).le
          (show 0 ≤ (w.law l).real u from measureReal_nonneg)]
  · rw [mul_assoc (_ + 1),mul_left_comm (scale i), ← beta]
    linarith only [mul_le_mul_of_nonneg_left small B.le,
      mul_nonneg (sq_nonneg δ) B.le,
      mul_le_mul_of_nonneg_left (show (w.mass ⊤).real u ≤ 1 from measureReal_le_one)
        (mul_pos pb B).le]

private theorem efficient (rank : t.base.rank = t.width)
    {u} (hu : MeasurableSet u) {ε} (he : 0 < ε) :
    ∀ᶠ k in q.outer, ∀ n, r.Most (fun l => (g l).Efficient (w.law l) q u ε (k,n)) ε := by
  have gt := (h.valid r.full)
  have b := gt.width_pos.trans_eq (h.width _)
  obtain ⟨δ,p,d⟩ := exists_between (lt_min b (show 0 < ε^2 / (t.width+3) from by positivity))
  obtain ⟨hd,e⟩ := lt_min_iff.mp d
  filter_upwards [cheap.efficient hu δ p, v.eventually_thin gt.bw b p] with k z thin n
  apply h.attempt m cheap pl hz v rank hu p he hd _ thin (z n)
  rw [mul_comm]
  exact ((lt_div_iff₀ (by positivity)).mp e).le

omit h pl hz in
theorem quota (h : Balance P s.good w t g)
    (pl : P.ValidOn s.good) (hz : Horizon s.good)
    (rank : t.base.rank = t.width) (acc : Accurate s P t) :
    Quota s P w q t.width g := by

  refine ⟨?_,h.scalar m cheap,fun a b _ c _ e => h.marker m cheap a b c e,
    fun hu _ he => h.efficient m cheap pl hz v rank hu he⟩
  intro p j B C d z ε he
  have rds := (h.reads _).mp (z r.full)
  filter_upwards [acc ε he] with n hn
  exact (h.lens rds (isOpen_error ..).measurableSet).mono (fun _ => le_rfl) (hn _ _ _ _ _ rds)

end Balance

/-- Raw grading, before restoring multipliers. -/
structure Grading (P : PrimePlaces R) (U : Set Nat.Primes) (w : Paint r Trial)
    (T : ℕ → SlotTape R L Trial) (G : Layer A → ℕ → SlotTape R L Trial) : Prop where
  balance (n) : Balance P U w (T n) (fun l => G l n)
  mult (l n) : (G l n).mult = r.width l
  proj (l) {n m} : n < m → ∃ f, (G l m).Projects (G l n) f

theorem Grading.layered (amp : HaveAmplification)
    {D : Base} [D.Valid] [D.R.Excess]
    (pl : D.P.ValidOn s.good) (hz : Horizon s.good)
    {T : ℕ → SlotTape D.R L Trial} {K} (z : Glass s D.P w q T K)
    {G} (h : Grading D.P s.good w T G) :
    HasLayers s D.P w := by
  choose S v a using fun l => amp (inv_pos.mpr (r.width_pos l))
    (fun n => (h.balance n).valid l)
    (fun n => ((h.balance n).width l).trans (z.width n))
    (fun n => by rw [h.mult,inv_mul_cancel₀ (r.width_pos l).ne'])
    (h.proj l)
  refine ⟨L,q,S,z.probe,v,fun n => ?_⟩
  rw [← z.width n]
  have b : Balance D.P s.good w (T n) (fun l => S l n) :=
    (h.balance n).amplified (fun l => (v l).valid _)
      (fun l => ((v l).width n).trans (z.width n).symm)
      (fun l => by rw [(v l).mult,h.mult,inv_mul_cancel₀ (r.width_pos l).ne'])
      (fun l => a l n)

  exact Balance.quota (fun l => (v l).mult _) (z.cheap n) z.probe b pl hz
    (by rw [(z.valid n).rank,z.mult,one_mul]) (z.accurate n)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
