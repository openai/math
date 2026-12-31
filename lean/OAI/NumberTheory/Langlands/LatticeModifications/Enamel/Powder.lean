module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.WashDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Warp

/-!
# Variance bound for the dust (mixed unary)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel Finset

private def Tuned (h : Dials) : Prop := (h.v.val : ℚ)⁻¹ ≤ h.drift

private structure Bound (h : Dials) (p : Pigment) (t : Token) : Prop where
  step : p.head ≤ mesh h.n + h.drift
  small : NoStep t → p.head ≤ h.drift
  grain : 0 < p.g → p.chip ≤ h.drift
  base : NoStep t → h.drift ≤ 1 → p.foot ≤ 1
  debit : p.debit ≤ 2

private lemma bound (S : Scheme) {h} (a : Tuned h) (t : Token) : Bound h (S.brush h t).p t := by
  have dn := h.drift_pos.le
  have dm := le_add_of_nonneg_left (a := h.drift) (mesh_pos h.n).le
  have low : h.beta + h.z ≤ h.drift := le_add_of_nonneg_right (thin_pos _).le
  have z : h.z ≤ h.drift := (le_add_of_nonneg_left h.beta_pos.le).trans low
  simp only [Scheme.brush]
  split
  · rename_i k e
    refine ⟨?_, fun w => (w k e).elim, fun i => (lt_irrefl 0 i).elim,
      fun w => (w k e).elim, by norm_num [Pigment.debit]⟩
    simp only [Dials.step]
    split
    · exact le_add_of_nonneg_right dn
    · exact h.enlarged_hi.trans (by rw [add_assoc]; exact add_le_add le_rfl low)
  · have m : (if S.tone t.addr.lane = .literal then h.z else thin h.n) ≤ h.drift := by
      split
      · exact z
      exact le_add_of_nonneg_left (add_nonneg h.beta_pos.le h.z_pos.le)
    exact ⟨m.trans dm, fun _ => m, fun i => (lt_irrefl 0 i).elim,
      fun _ e => by simpa [Pigment.foot] using m.trans e, by norm_num [Pigment.debit]⟩
  · split
    · have q : h.z / 4 ≤ h.drift := (div_le_self h.z_pos.le (by decide)).trans z
      exact ⟨q.trans dm, fun _ => q, fun _ => z, fun _ _ => (S.literal_foot h).le,
        (S.literal_debit h).le⟩
    · have q : h.beta ≤ h.drift := (le_add_of_nonneg_right h.z_pos.le).trans low
      exact ⟨q.trans dm, fun _ => q, fun _ => a, fun _ e => (Scheme.old_foot h).le.trans (q.trans e),
        (Scheme.old_debit h).le.trans (by decide)⟩

variable {S : Scheme} {d : Draft} {t : Token} {A : Tokens}

private lemma fan_one (S : Scheme) : 1 ≤ (S.fan.val : ℚ) :=
  Nat.one_le_cast.mpr S.fan.pos

private lemma chip (a : Tuned (dials d)) {x} (hx : x ∈ ink S d t) :
    x.col = S.col ∧ x.q ≤ mesh d.n + (dials d).drift := by
  rw [ink_eq] at hx
  refine ⟨Brush.col_eq hx, ?_⟩
  have b := bound S a t
  rcases mem_union.mp hx with k | k
  · obtain ⟨_, _, rfl⟩ := mem_image.mp k
    rw [Brush.plus_q (S.valid _ _)]
    exact b.step
  obtain ⟨_, hg, i⟩ := mem_biUnion.mp k
  obtain ⟨_, j, rfl⟩ := mem_image.mp hg
  obtain ⟨_, _, rfl⟩ := mem_image.mp i
  rw [Brush.minus_q (S.valid _ _)]
  exact (b.grain ((Nat.zero_le _).trans_lt (mem_range.mp j))).trans
    (le_add_of_nonneg_left (mesh_pos _).le)

private lemma wd {g} (k : g ∈ S.dust d A) : weight g = S.width g := by
  obtain ⟨_, _, y⟩ := mem_biUnion.mp k
  exact weight_width (fun _ x => Brush.col_eq (Brush.grains_sub y x))

private lemma wb : weight (S.base d A) = S.width (S.base d A) :=
  weight_width (fun _ => Scheme.base_col)

private lemma grain_le {g} (k : g ∈ S.dust d A) :
    weight g ≤ S.fan.val * (S.width g / (S.arity g).val) := by
  have b : ((S.arity g).val : ℚ) ≤ S.fan.val := by
    rw [Scheme.arity]
    split
    · exact le_rfl
    · simpa using fan_one S
  rw [← wd k, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (weight _)]
  exact mul_le_mul_of_nonneg_right b (weight_nonneg g)

private lemma grain_small (a : Tuned (dials d)) {g} (k : g ∈ S.dust d A) :
    weight g ≤ S.fan.val * (dials d).drift := by
  apply (grain_le k).trans
  obtain ⟨t, _, y⟩ := mem_biUnion.mp k
  obtain ⟨_, i, rfl⟩ := mem_image.mp y
  rw [Scheme.grain_debit (mem_range.mp i)]
  gcongr
  exact (bound S a t).grain ((Nat.zero_le _).trans_lt (mem_range.mp i))

private lemma load_bound (a : Tuned (dials d))
    (h : ∀ t ∈ A, NoStep t) (small : ∀ t ∈ A, (dials d).drift ≤ 1) :
    load S d A ≤ A.card + S.fan.val * (A.card * 2 : ℚ) := by
  apply add_le_add
  · rw [wb, Scheme.width, Scheme.base_width]
    exact (sum_le_sum (fun t k => (bound S a t).base (h t k) (small t k))).trans (by simp)
  have c : S.debit (S.dust d A) ≤ A.card * 2 := by
    rw [Scheme.debit_eq, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun t _ => (bound S a t).debit)
  apply le_trans _ (mul_le_mul_of_nonneg_left c (by positivity))
  rw [Scheme.debit, mul_sum]
  exact sum_le_sum (fun _ => grain_le)

@[expose] public def constant (S : Scheme) : ℚ :=
  S.fan.val * (1 + 2 * S.fan.val)

private lemma powder (a : Tuned (dials d))
    (h : ∀ t ∈ A, NoStep t) (small : ∀ t ∈ A, (dials d).drift ≤ 1) :
    variance S d A ≤ constant S * (A.card * (dials d).drift) := by
  have v : variance S d A ≤ S.fan.val * (dials d).drift * load S d A := by
    refine variance_le ?_ (fun _ => grain_small a)
    intro x hx
    obtain ⟨t, k, i⟩ := mem_biUnion.mp hx
    obtain ⟨_, _, rfl⟩ := mem_image.mp i
    rw [Brush.plus_q (S.valid _ _)]
    exact ((bound S a t).small (h t k)).trans
      (le_mul_of_one_le_left (dials d).drift_pos.le (fan_one _))
  have d0 := (dials d).drift_pos
  refine v.trans ((mul_le_mul_of_nonneg_left (load_bound a h small) (by positivity)).trans ?_)
  unfold constant
  exact le_of_eq (by ring)

private lemma bn : bill S d A = S.net d A := by
  rw [bill, wb]
  congr 1
  exact sum_congr rfl fun _ k => by rw [wd k]

public lemma film {T : Tray} {m : ℕ} {ε : ℚ}
    (L : S.Legible d T) (e : ∀ p ∈ T, p.zoom = m)
    (a : ((dials d).v.val : ℚ)⁻¹ ≤ (dials d).drift)
    (r : T.kit.tokens.card * (dials d).drift < 1)
    (g : mesh d.n + T.kit.tokens.card * (dials d).drift < ε)
    (v : constant S * (T.kit.tokens.card * (dials d).drift) < ε) :
    Film S d m T ε := by
  have small (t) (h : t ∈ T.kit.tokens) : (dials d).drift ≤ T.kit.tokens.card * (dials d).drift :=
    le_mul_of_one_le_left (dials d).drift_pos.le
      (Nat.one_le_cast.mpr (card_pos.mpr ⟨t, h⟩))
  have sub {A} (k : A ⊆ T.kit.tokens) :
      A.card * (dials d).drift ≤ T.kit.tokens.card * (dials d).drift :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card k)) (dials d).drift_pos.le
  refine ⟨scan L e, fun _ => L.n, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k x i
    obtain ⟨y, z⟩ := chip a i
    exact ⟨y, z.trans_lt ((add_le_add le_rfl (small t k)).trans_lt g)⟩
  · intro t _ u _ n
    rw [ink_eq, ink_eq]
    exact Brush.fresh n
  · intro t _ k l h
    simp [Scheme.base, Scheme.tag, Scheme.dust, Brush.paid, Brush.grains,
      Scheme.brush, h, range_one]
  · intro A k
    rw [bn]
    refine ⟨sub_nonneg.mp (L.net_nonneg k), sub_lt_iff_lt_add'.mp ?_, fun _ => L.width_support k⟩
    exact ((L.net_drift k).trans (sub k)).trans_lt
      ((le_add_of_nonneg_left (mesh_pos _).le).trans_lt g)
  · intro A k n
    refine (powder a n (fun t i => (small t (k i)).trans r.le)).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left (sub k) (by unfold constant; positivity)).trans_lt v

end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
