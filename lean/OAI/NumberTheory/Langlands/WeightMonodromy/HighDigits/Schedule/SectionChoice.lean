module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Sharp

/-!
# Changing representatives at bounded cost

For uniform implied constants in the sharp counts supplementary to MS7.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Schedule

open ArithmeticGeometry.Langlands

open _root_.NumberField Module Polynomial

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K} {R : ℝ}
  (p : Schedule c R) (r s : Digits c)
  {L : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
private lemma compare (hr : r.C ≤ L) (hs : s.C ≤ L)
    {I X : Type} [Finite I] (n : ℕ) (read : X → I → Word K (p.b n))
    (value : (I → 𝓞 E) →+ integers K) :
    let size q := (Set.range fun x => p.tailAt q n (value fun i => q.rep (read x i))).ncard
    (size r : ℝ) ≤ size s * ((2 * (3 * L) + 1) ^ finrank ℚ E) ^ (Nat.card I + 1) := by
  dsimp only
  have : 0 < L := lt_of_lt_of_le r.pos hr
  -- boundedly many possible small errors in each degree
  let S m : Set (𝓞 E) :=
    {z | c.red m z = 0 ∧ house (z : E) ≤ 3 * L * c.base ^ m}
  have pack m := c.packing (n := m) (T := 3 * L) (by positivity) 0 (S := S m) (fun _ hz => hz)
  have fin (m) : Finite (S m) := (pack m).1
  let carry {m} (u v : Word K m) : S m :=
    ⟨r.rep u - s.rep v - r.rep (u - v), by
      refine ⟨by simp only [map_sub, Digits.sectionRep, sub_self], ?_⟩
      rw [house, canonicalEmbedding.norm_le_iff]
      intro σ
      change ‖σ ((r.rep u : E) - s.rep v - r.rep (u - v))‖ ≤ _
      rw [map_sub, map_sub]
      refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
        (add_le_add (r.short _ _) (s.short _ _))) (r.short _ _)).trans ?_)
      rw [← add_mul, ← add_mul]
      gcongr
      · exact pow_nonneg c.base_pos.le m
      · linarith⟩
  let raw (q : Digits c) x := value (fun i => q.rep (read x i))
  let f q x := p.tailAt q n (raw q x)
  let input x i := carry (read x i) (read x i)
  let output x := carry (Word.mk (p.d n) (raw r x)) (Word.mk _ (raw s x))
  -- r-output determined by s-output and selected carries. First
  -- subtract the inputs (therefore also the values). Then subtract the tails.
  have determine (x y) (a : f s x = f s y) (b : input x = input y)
      (d : output x = output y) : f r x = f r y := by
    have diff : raw r x - raw s x = raw r y - raw s y := by
      unfold raw
      rw [← map_sub, ← map_sub]
      refine congrArg value (funext fun i => ?_)
      simpa [input, carry] using congrArg Subtype.val (congrFun b i)
    refine (sub_left_inj (a := f s x)).mp ?_
    conv_rhs => rw [a]
    unfold f tailAt
    rw [sub_sub_sub_comm, ← map_sub, ← map_sub (c.red n), diff]
    conv_rhs => rw [sub_sub_sub_comm, ← map_sub, ← map_sub (c.red n)]
    have t := congrArg Subtype.val d
    simp only [output, carry, ← map_sub, diff, sub_left_inj] at t
    rw [t]
  choose g hg using (show ∀ z : Set.range (f r), ∃ x, f r x = z from fun z => z.property)
  let enc (z : Set.range (f r)) :=
    ((⟨f s (g z), (g z), rfl⟩ : Set.range (f s)), input (g z), output (g z))
  have inj : Function.Injective enc := by
    intro z w h
    ext
    rw [← hg, ← hg]
    simp only [enc, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact determine _ _ h.1 h.2.1 h.2.2
  have le := (Nat.cast_le (α := ℝ)).mpr (Nat.card_le_card_of_injective enc inj)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun] at le
  simp only [Nat.card_coe_set_eq, Nat.cast_mul, Nat.cast_pow] at le
  rw [pow_succ]
  refine le.trans ?_
  gcongr
  · exact (pack _).2
  · exact (pack _).2

theorem compare_full (hr : r.C ≤ L) (hs : s.C ≤ L)
    (P : (integers K)[X]) (n : ℕ) :
    (p.full r P n : ℝ) ≤
      p.full s P n * ((2 * (3 * L) + 1) ^ finrank ℚ E) ^ (P.natDegree + 1) := by
  let value : (Fin P.natDegree → 𝓞 E) →+ integers K := {
    toFun := fun x => ∑ i, (X ^ p.j n %ₘ P).coeff i.val * c.int (x i)
    map_zero' := by simp
    map_add' := by simp [mul_add, Finset.sum_add_distrib]
  }
  have h := compare p r s hr hs n id value
  rw [Nat.card_fin] at h
  exact h

theorem compare_single (hr : r.C ≤ L) (hs : s.C ≤ L)
    (P : (integers K)[X]) (n : ℕ) :
    (p.single r P n : ℝ) ≤
      p.single s P n * ((2 * (3 * L) + 1) ^ finrank ℚ E) ^ 2 := by
  let value : (Unit → 𝓞 E) →+ integers K := {
    toFun := fun x => (X ^ p.j n %ₘ P).coeff (P.natDegree - 1) * c.int (x ())
    map_zero' := by simp
    map_add' := by simp [mul_add]
  }
  have h := compare p r s hr hs n (fun x _ => x) value
  rw [Nat.card_unique] at h
  exact h

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Schedule
