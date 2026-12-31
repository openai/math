module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Ratio

/-!
# From isolated-coordinate lift pairs to equal polynomials

Applied with the two minimal polynomials of operators (left action of
a Weil element) on active row spaces, after choosing orientation so the
first degree is at least the second one.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Ratio

open ArithmeticGeometry.Langlands
open Filter NumberField Polynomial

variable {E : Type} [Field E] [NumberField E]
variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable {c : Codec E K} {d : Codec E L}

def Rec (A : Clock c) (n : ℕ) (f : K[X]) (w : ℕ → 𝓞 E) : Prop :=
  ∑ j ∈ Finset.range (f.natDegree + 1),
    Word.red _ (f.coeff j) * c.red (A.t n) (w j) = 0

variable {A : Clock c} {B : Clock d} {f : K[X]} {g : L[X]}
variable {n k : ℕ} {u v w : ℕ → 𝓞 E}

theorem Rec.sub (h : Rec A n f u) (h' : Rec A n f v) : Rec A n f (u - v) := by
  unfold Rec at *
  simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib, h, h', sub_self]

private theorem split (h : Rec A n f w) (hf : f.Monic) :
    ∑ j ∈ Finset.range f.natDegree, Word.red _ (f.coeff j) * c.red (A.t n) (w j)
      = c.red _ (-w f.natDegree) := by
  rw [map_neg, ← add_eq_zero_iff_eq_neg]
  rwa [Rec, Finset.sum_range_succ, hf.coeff_natDegree, Word.red_one, one_mul] at h

private theorem coeff (h : Rec A n f w) (hf : f.Monic) (hk : k < f.natDegree)
    (hw : ∀ j < f.natDegree, j ≠ k → w j = 0) :
    Match A n (f.coeff k) (w k) (-w f.natDegree) := by
  rw [Match, ← split h hf, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  intro j hj ne
  rw [hw j (Finset.mem_range.mp hj) ne, map_zero, mul_zero]

def Isolate (A : Clock c) (B : Clock d) (n : ℕ) (r : ℝ) (f : K[X]) (g : L[X]) : Prop :=
  ∀ k < f.natDegree, ∃ w : ℕ → 𝓞 E,
    Rec A n f w ∧ Rec B n g w ∧
    (∀ j ≤ f.natDegree, house (w j : E) ≤ r) ∧
    w k ≠ 0 ∧ (∀ j < f.natDegree, j ≠ k → w j = 0)

theorem Isolate.degree_le {r} (h : Isolate A B n r f g)
    (hr : r < Real.exp n) (hg : g.Monic) :
    f.natDegree ≤ g.natDegree := by
  by_contra! gt
  obtain ⟨w, _, rec', bd, nz, zero⟩ := h _ gt
  refine nz (B.space n _ ?_ ((bd _ gt.le).trans_lt hr))
  have e := split rec' hg
  rw [Finset.sum_eq_zero, map_neg] at e
  · exact neg_eq_zero.mp e.symm
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [zero j (hj'.trans gt) hj'.ne, map_zero, mul_zero]

theorem poly_eq (apart : Apart A B) {R} (hR : Tiny R) (hf : f.Monic) (hg : g.Monic)
    (nf : ∀ k, ‖f.coeff k‖ ≤ 1) (ng : ∀ k, ‖g.coeff k‖ ≤ 1)
    (gf : g.natDegree ≤ f.natDegree)
    (h : ∀ᶠ n in atTop, Isolate A B n (R n) f g) :
    ∃ F : E[X], F.map c.emb = f ∧ F.map d.emb = g := by
  have de : g.natDegree = f.natDegree := by
    obtain ⟨n, hn, hr⟩ := (h.and (hR 1)).exists
    exact le_antisymm gf (hn.degree_le (by simpa using hr) hg)
  have lift (k : ℕ) (hk : k ∈ Finset.range (f.natDegree + 1)) :
      ∃ x, c.emb x = f.coeff k ∧ d.emb x = g.coeff k := by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rcases hk.eq_or_lt with eq | lt
    · exact ⟨1, by rw [eq, map_one, hf.coeff_natDegree],
        by rw [eq, ← de, map_one, hg.coeff_natDegree]⟩
    apply global apart hR (nf _) (ng _)
    filter_upwards [h] with n hn
    obtain ⟨w, wa, wb, bd, nz, zero⟩ := hn k lt
    refine ⟨_, _, ⟨nz, bd _ hk, ?_⟩, coeff wa hf lt zero, ?_⟩
    · simpa [house] using bd _ le_rfl
    rw [← de]
    exact coeff wb hg (by rwa [de]) (by rwa [de])
  choose! x e e' using lift
  refine ⟨∑ k ∈ Finset.range (f.natDegree + 1), monomial k (x k), ?_, ?_⟩
  · rw [Polynomial.map_sum]
    refine Eq.trans ?_ f.as_sum_range.symm
    exact Finset.sum_congr rfl fun k hk ↦ by rw [map_monomial, e k hk]
  · rw [Polynomial.map_sum]
    refine Eq.trans ?_ g.as_sum_range.symm
    rw [de]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [map_monomial, e' k hk]

variable {G D : Type} [AddCommGroup G] [Finite G]

/-- Collision by translates in many directions. -/
theorem collision (S : Set G) (h : Nat.card G < S.ncard * Nat.card D)
    (t : D → G) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ a b, a ≠ b ∧ x - y = t a - t b := by
  let φ (v : S × D) := (v.1 : G) - t v.2
  have ne : ¬ Function.Injective φ := by
    intro i
    have bd := Nat.card_le_card_of_injective _ i
    rw [Nat.card_prod, Nat.card_coe_set_eq] at bd
    exact h.not_ge bd
  unfold Function.Injective at ne
  push Not at ne
  obtain ⟨⟨x, a⟩, ⟨y, b⟩, e, n⟩ := ne
  change (x : G) - t a = y - t b at e
  refine ⟨x, x.2, y, y.2, a, b, ?_, sub_eq_sub_iff_sub_eq_sub.mp e⟩
  rintro rfl
  exact n (Prod.ext (Subtype.ext (sub_left_inj.mp e)) rfl)

theorem isolate_of_density {r : ℝ} (hr : 2 * r < Real.exp n)
    (S : Set G) (h : Nat.card G < S.ncard * Nat.card D)
    (resp : ℕ → G →+ Word K (A.t n))
    (lifts : ∀ x ∈ S, ∃ w : ℕ → 𝓞 E, Rec A n f w ∧ Rec B n g w ∧
      ∀ j ≤ f.natDegree, house (w j : E) ≤ r ∧ c.red _ (w j) = resp j x)
    (dirs : ∀ k < f.natDegree, ∃ t : D → G, Function.Injective (resp k ∘ t) ∧
      ∀ j < f.natDegree, j ≠ k → ∀ a, resp j (t a) = 0) :
    Isolate A B n (2 * r) f g := by
  intro k hk
  obtain ⟨t, inj, kern⟩ := dirs k hk
  obtain ⟨x, sx, y, sy, a, b, ne, eq⟩ := collision S h t
  obtain ⟨u, ua, ub, ue⟩ := lifts x sx
  obtain ⟨v, va, vb, ve⟩ := lifts y sy
  have bd j (hj : j ≤ f.natDegree) : house ((u - v) j : E) ≤ 2 * r := by
    rw [two_mul]
    refine le_trans ?_ (add_le_add (ue j hj).1 (ve j hj).1)
    rw [Pi.sub_apply]
    push_cast
    rw [house, map_sub]
    exact norm_sub_le ..
  have red j (hj : j ≤ f.natDegree) :
      c.red _ ((u - v) j) = resp j (t a) - resp j (t b) := by
    rw [← map_sub, ← eq, map_sub, Pi.sub_apply, map_sub, (ue j hj).2, (ve j hj).2]
  refine ⟨u - v, ua.sub va, ub.sub vb, bd, ?_, ?_⟩
  · intro z
    exact ne (inj (sub_eq_zero.mp (by
      rw [Function.comp_apply, Function.comp_apply, ← red k hk.le, z, map_zero])))
  · intro j hj jk
    apply A.space n _ _ ((bd j hj.le).trans_lt hr)
    rw [red j hj.le, kern j hj jk, kern j hj jk, sub_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Ratio
