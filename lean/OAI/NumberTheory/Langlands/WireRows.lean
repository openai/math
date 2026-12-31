module

public import OAI.NumberTheory.Langlands.WireTensor
public import OAI.NumberTheory.Langlands.LMSRows

/-!
# Rows for the thermal seam

Grade tracks the logarithm of the multiplicity of a raw label,
not just its scaled entropy. This makes the comparison of
different ranks exact even in seam calculations with subleading terms.
We can have different counts—and dimensions—on the very same object
if given a different grading; no cross-grade arrows are used.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Matrix Topology Real Classical
open scoped Ac

abbrev LogGrade := Multiplicative (Germ u.f ℝ)

namespace LogGrade

def repr (g : LogGrade) : ℕ → ℝ := Quotient.out (Multiplicative.toAdd g)

def mk (x : ℕ → ℝ) : LogGrade := Multiplicative.ofAdd (Germ.ofFun x)

lemma mk_eq {x y : ℕ → ℝ} : mk x = mk y ↔ x =ᶠ[u.f] y := Germ.coe_eq

lemma mk_repr (g : LogGrade) : mk (repr g) = g := Quotient.out_eq _

lemma repr_mk (x : ℕ → ℝ) : repr (mk x) =ᶠ[u.f] x := mk_eq.mp (mk_repr _)

lemma repr_one : ∀ᶠ n in u.f, repr 1 n = 0 := repr_mk (fun _ => 0)

lemma repr_mul (g h : LogGrade) :
    ∀ᶠ n in u.f, repr (g * h) n = repr g n + repr h n := by
  apply mk_eq.mp
  rw [mk_repr]
  change _ = mk (repr g) * mk (repr h)
  rw [mk_repr, mk_repr]

def Valid (g : LogGrade) : Prop :=
  ∃ r, Tendsto (fun n => repr g n / reps n) u.f (𝓝 r)

lemma valid_one : Valid 1 := ⟨0, tendsto_const_nhds.congr' <|
  repr_one.mono fun n hn => by dsimp; rw [hn, zero_div]⟩

lemma Valid.mul {g h : LogGrade} (hg : Valid g) (hh : Valid h) : Valid (g * h) := by
  obtain ⟨r, hr⟩ := hg
  obtain ⟨s, hs⟩ := hh
  exact ⟨_, (hr.add hs).congr' ((repr_mul g h).mono fun n hn => by dsimp; rw [hn, add_div])⟩

def rate (g : LogGrade) : ℝ := limUnder u.f (fun n => repr g n / reps n)

lemma tendsto_rate {g : LogGrade} (hg : Valid g) :
    Tendsto (fun n => repr g n / reps n) u.f (𝓝 (rate g)) := by
  obtain ⟨r, hr⟩ := hg
  rwa [rate, hr.limUnder_eq]

/-- Active rows, recording a dimension. -/
structure Counts (g : LogGrade) (X : Wires) (d : ℝ) : Prop where
  nonempty (n : ℕ) : Nonempty (X.Raw n)
  valid : Valid g
  pos : 0 < d
  eq : ∀ᶠ n in u.f, Nat.card (X.Raw n) = exp (repr g n) * d

variable {X Y : Wires} {g h : LogGrade} {d e : ℝ}

lemma Counts.unique (hd : Counts g X d) (he : Counts g X e) : d = e := by
  obtain ⟨n, h₁, h₂⟩ := (hd.eq.and he.eq).exists
  exact mul_left_cancel₀ (exp_ne_zero _) (h₁.symm.trans h₂)

lemma counts_one : Counts 1 (tUnit Wires) 1 := by
  refine ⟨fun _ => ⟨()⟩, valid_one, one_pos, ?_⟩
  filter_upwards [repr_one] with n hn
  simp [Raw_unit, hn]

lemma Counts.mul (hx : Counts g X d) (hy : Counts h Y e) :
    Counts (g * h) (X ⊗ₒ Y) (d * e) := by
  refine ⟨fun n => ⟨((hx.nonempty n).some, (hy.nonempty n).some)⟩,
    hx.valid.mul hy.valid, mul_pos hx.pos hy.pos, ?_⟩
  filter_upwards [hx.eq, hy.eq, repr_mul g h] with n hd he hn
  rw [Raw_tensor, Nat.card_prod, Nat.cast_mul, hd, he, hn, exp_add, mul_mul_mul_comm]

set_option backward.isDefEq.respectTransparency.types false in
lemma Counts.sum (hx : Counts g X d) (hy : Counts g Y e) :
    Counts g (bip X Y) (d + e) := by
  refine ⟨fun n => (hx.nonempty n).map Sum.inl, hx.valid, add_pos hx.pos hy.pos, ?_⟩
  filter_upwards [hx.eq, hy.eq] with n hd he
  rw [Raw_bip, Nat.card_sum, Nat.cast_add, hd, he, mul_add]

def dim (g : LogGrade) (X : Wires) : ℝ := Classical.epsilon (Counts g X)

lemma counts (hx : ∃ d, Counts g X d) : Counts g X (dim g X) :=
  Classical.epsilon_spec hx

end LogGrade

open LogGrade

set_option backward.isDefEq.respectTransparency.types false in
lemma card_iso {X Y : Wires} (e : IsoA X Y) :
    ∀ᶠ n in u.f, Nat.card (X.Raw n) = Nat.card (Y.Raw n) := by
  have h := (Mor.Writes.rep e.hom).seq (.rep e.inv)
  have k := (Mor.Writes.rep e.inv).seq (.rep e.hom)
  rw [e.hom_inv] at h
  rw [e.inv_hom] at k
  filter_upwards [h.eventuallyEq (.aid _), k.eventuallyEq (.aid _)] with n hn kn
  have l := trace_mul_comm (e.inv.wireMat n) (e.hom.wireMat n)
  rw [hn, kn] at l
  simpa [Nat.card_eq_fintype_card] using l

lemma LogGrade.Counts.dim_eq {g X d} (h : Counts g X d) :
    dim g X = d :=
  (counts ⟨_, h⟩).unique h

instance : Rows Wires where
  Grade := LogGrade
  Active g X := ∃ d, Counts g X d
  active_one := ⟨_, counts_one⟩
  active_mul hx hy := ⟨_, (counts hx).mul (counts hy)⟩
  active_sum hx hy := ⟨_, (counts hx).sum (counts hy)⟩
  dim := dim
  dim_pos h := (counts h).pos
  dim_one := counts_one.dim_eq
  dim_mul hx hy := ((counts hx).mul (counts hy)).dim_eq
  dim_sum hx hy := ((counts hx).sum (counts hy)).dim_eq
  dim_iso hx hy e := by
    obtain ⟨n, hn, h, k⟩ := ((card_iso e).and ((counts hx).eq.and (counts hy).eq)).exists
    rw [hn, k] at h
    exact mul_left_cancel₀ (exp_ne_zero _) h.symm

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread

namespace OAI.NumberTheory.Langlands.Row

open WeightMonodromy.Thread Filter Topology Real

variable (A B : Row Wires)

/-- Raw basis. -/
@[implicit_reducible] def Raw (n : ℕ) : Type := A.obj.Raw n

lemma wire_counts : LogGrade.Counts A.grade A.obj A.dim :=
  LogGrade.counts A.active

instance (n : ℕ) : Nonempty (A.Raw n) := A.wire_counts.nonempty n
instance (n : ℕ) : Fintype (A.Raw n) := Col.ft A.obj n

lemma Raw_one (n : ℕ) : Raw (1 : Row Wires) n = Unit := rfl

lemma Raw_sum {A B : Row Wires} (h : A.Same B) (n : ℕ) :
    h.sum.Raw n = (A.Raw n ⊕ B.Raw n) := rfl

lemma Raw_mul (n : ℕ) : (A * B).Raw n = (A.Raw n × B.Raw n) := rfl

/-- Scaled information content of raw basis, depending only on grade. -/
def rate : ℝ := LogGrade.rate A.grade

lemma raw_logCard : ∀ᶠ n in u.f, logCard (A.Raw n) = LogGrade.repr A.grade n + log A.dim := by
  filter_upwards [A.wire_counts.eq] with n hn
  change (Nat.card (A.Raw n) : ℝ) = _ at hn
  rw [logCard, hn, log_mul (exp_ne_zero _) A.dim_ne_zero, log_exp]

lemma tendsto_rate :
    Tendsto (fun n => logCard (A.Raw n) / reps n) u.f (𝓝 A.rate) := by
  rw [← add_zero A.rate]
  refine (LogGrade.tendsto_rate A.wire_counts.valid).add
    ((tendsto_const_nhds (x := log A.dim)).div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_reps))
    |>.congr' ?_
  filter_upwards [A.raw_logCard] with n hn
  simp only [Function.comp_apply]
  rw [hn, add_div]

lemma rate_nonneg : 0 ≤ A.rate :=
  ge_of_tendsto A.tendsto_rate <|
    Eventually.of_forall fun _ => div_nonneg (logCard_nonneg _) (by positivity)

lemma rate_mul : (A * B).rate = A.rate + B.rate :=
  tendsto_nhds_unique (A * B).tendsto_rate (by
    simp_rw [Raw_mul, logCard_prod, add_div]
    exact A.tendsto_rate.add B.tendsto_rate)

lemma Same.rate_eq {A B : Row Wires} (h : A.Same B) : A.rate = B.rate :=
  congrArg LogGrade.rate h

end OAI.NumberTheory.Langlands.Row
