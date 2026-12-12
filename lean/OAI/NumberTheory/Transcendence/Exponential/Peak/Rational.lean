module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Approx
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Mass

/-! # Merging rational domains

Given finitely many rational domains in a chart and a mass function,
we construct a new chart whose unit domain is contained in their union
and covers all but ε mass of the union.

First present domains using polynomials over algebraic numbers, by
approximation. We can present their union as max |fᵢ| ≥ max |gⱼ| on
the unit domain (including g=1). To within ε mass we can even use just
one f, by taking a suitable linear combination, exploiting the infinite
residue field. Lastly change chart to include coordinates gⱼ/f.
-/

public section

open AlgebraicGeometry MvPolynomial IsUltrametricDist

namespace OAI.NumberTheory.Transcendence.Exponential.Peak.Dagger

variable {p : ℕ} [Fact p.Prime] {G : AGp (Sp qbar)} {ρ : qbar →+* ℂ_[p]}
  (r : AChart G.alg.π)

local notation "P" => MvPolynomial r.I qbar
local notation "Pts" => G.pt (Sp.pt ρ)

private noncomputable def eva (x : Pts) : P →+* ℂ_[p] :=
  eval₂Hom ρ (r.ev x.val)

private def piece (q : Finset P) (f : P) : Set Pts :=
  { x ∈ unitDomain ρ r | ∀ g ∈ q, ‖eva r x g‖ ≤ ‖eva r x f‖ }

private lemma norm_sub_le_max (a b : ℂ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max a (-b)

private lemma perturb {ι : Type} (a : ι) (s : Finset ι) {u v : ι → ℂ_[p]}
    (h : ∀ i, ‖u i - v i‖ < 1)
    (hu : 1 ≤ ‖u a‖ ∧ ∀ i ∈ s, ‖u i‖ ≤ ‖u a‖) :
    1 ≤ ‖v a‖ ∧ ∀ i ∈ s, ‖v i‖ ≤ ‖v a‖ := by
  have he : ‖u a‖ ≤ ‖v a‖ := by
    have t := norm_add_le_max (u a - v a) (v a)
    rw [sub_add_cancel, le_max_iff] at t
    exact t.resolve_left ((h a).trans_le hu.1).not_ge
  refine ⟨hu.1.trans he, fun i hi => le_trans ?_ he⟩
  rw [← sub_sub_cancel (u i) (v i)]
  exact (norm_sub_le_max ..).trans (max_le (hu.2 i hi) ((h i).le.trans hu.1))

private lemma rational_eq_piece {S : Set Pts} (hS : isRational r S) :
    ∃ q f, 1 ∈ q ∧ S = piece r q f := by
  classical
  obtain ⟨a, l, rfl⟩ := hS
  choose z hz using fun s : Series p r.I => s.poly_approx ρ 1 zero_lt_one
  refine ⟨insert 1 (l.image z), z a, Finset.mem_insert_self .., ?_⟩
  ext x
  simp only [piece, Set.mem_ofPred, Finset.forall_mem_insert, map_one, norm_one,
    Finset.forall_mem_image]
  refine and_congr_right (fun hx => ?_)
  let u (s : Series p r.I) := s.value (r.ev x.val)
  let v s := eva r x (z s)
  have h (s) : ‖u s - v s‖ < 1 := hz s _ hx.2
  exact ⟨perturb a l h, perturb a l (u := v) (v := u) (fun s => by rw [norm_sub_rev]; exact h s)⟩

open scoped Pointwise

private def region (q l : Finset P) : Set Pts := ⋃ f ∈ l, piece r q f

private lemma region_mul [DecidableEq P] (q q' l : Finset P) (hq' : 1 ∈ q') :
    region (ρ := ρ) r (q * q') (l * q') = region r q l := by
  ext x
  simp only [region, Set.mem_iUnion, piece, Set.mem_ofPred]
  obtain ⟨a, ha, h⟩ := q'.exists_max_image (fun g => ‖eva r x g‖) ⟨_, hq'⟩
  have pos : 0 < ‖eva r x a‖ := lt_of_lt_of_le (by simp) (h 1 hq')
  constructor
  · rintro ⟨i, hi, hx, h'⟩
    obtain ⟨f, hf, b, hb, rfl⟩ := Finset.mem_mul.mp hi
    refine ⟨f, hf, hx, fun g hg => ?_⟩
    have e := h' _ (Finset.mul_mem_mul hg ha)
    rw [map_mul, map_mul, norm_mul, norm_mul] at e
    exact le_of_mul_le_mul_right (e.trans (mul_le_mul_of_nonneg_left (h b hb) (norm_nonneg _))) pos
  · rintro ⟨f, hf, hx, h'⟩
    refine ⟨_, Finset.mul_mem_mul hf ha, hx, fun g hg => ?_⟩
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.mp hg
    rw [map_mul, map_mul, norm_mul, norm_mul]
    exact mul_le_mul (h' b hb) (h c hc) (norm_nonneg _) (norm_nonneg _)

private lemma rational_biUnion (d : Finset (Set Pts)) (hd : ∀ S ∈ d, isRational r S) :
    ∃ q l, 1 ∈ q ∧ (⋃ S ∈ d, S) = region r q l := by
  classical
  induction d using Finset.induction_on with
  | empty => exact ⟨{1}, ∅, by simp [region]⟩
  | insert S d _ ih =>
    rw [Finset.forall_mem_insert] at hd
    obtain ⟨q, f, hq, rfl⟩ := rational_eq_piece _ hd.1
    obtain ⟨q', l, hq', e⟩ := ih hd.2
    refine ⟨q * q', ({f} : Finset P) * q' ∪ l * q,
      by simpa using Finset.mul_mem_mul hq hq', ?_⟩
    rw [Finset.set_biUnion_insert, e,
      show piece (ρ := ρ) r q f = region r q {f} by simp [region],
      ← region_mul r q q' _ hq', ← region_mul r q' q _ hq, mul_comm q' q]
    exact (Finset.set_biUnion_union ..).symm

/-! ## Working with mass -/

private lemma new_residue (ρ : qbar →+* ℂ_[p]) (l : Finset qbar)
    (hl : ∀ a ∈ l, ‖ρ a‖ ≤ 1) :
    ∃ b, ‖ρ b‖ ≤ 1 ∧ ∀ a ∈ l, ‖ρ b - ρ a‖ = 1 := by
  rcases l.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  let F := ∏ a ∈ l, (Polynomial.X - Polynomial.C a)
  have d : 0 < (F - Polynomial.C 1).degree := by
    unfold F
    rw [← Polynomial.natDegree_pos_iff_degree_pos, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simpa using hne.card_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root _ d.ne'
  let f a := ‖ρ b - ρ a‖
  have e : ∏ a ∈ l, f a = 1 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, F, Polynomial.eval_prod,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hb
    simpa [f, norm_prod] using congrArg (fun z => ‖ρ z‖) hb
  have small : ‖ρ b‖ ≤ 1 := by
    by_contra! h
    have g (a) (ha : a ∈ l) : 1 < f a := by
      have t := norm_add_le_max (ρ b - ρ a) (ρ a)
      rw [sub_add_cancel, le_max_iff] at t
      exact h.trans_le (t.resolve_right ((hl _ ha).trans_lt h).not_ge)
    exact (Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => zero_lt_one) g hne).ne (by simp [e])
  have le (a) (ha : a ∈ l) : f a ≤ 1 := (norm_sub_le_max ..).trans (max_le small (hl a ha))
  refine ⟨_, small, fun a ha => le_antisymm (le a ha) ?_⟩
  by_contra! h
  have nz := Finset.prod_ne_zero_iff.mp (e.trans_ne one_ne_zero)
  exact (Finset.prod_lt_prod₀ (f := f) (fun a ha => (norm_nonneg _).lt_of_ne (nz a ha).symm)
    le ⟨a, ha, h⟩).ne (by simp [e])

private lemma piece_add (q : Finset P) (f g : P) :
    piece (ρ := ρ) r q (f + g) ⊆ piece r q f ∪ piece r q g := by
  rintro x ⟨hx, h⟩
  rw [map_add] at h
  rcases le_max_iff.mp (norm_add_le_max (eva r x f) (eva r x g)) with le | le
  · exact Or.inl ⟨hx, fun b hb => (h b hb).trans le⟩
  · exact Or.inr ⟨hx, fun b hb => (h b hb).trans le⟩

private lemma piece_sub (q : Finset P) (f g : P) :
    piece (ρ := ρ) r q (f - g) ⊆ piece r q f ∪ piece r q g := by
  rw [sub_eq_add_neg]
  apply (piece_add ..).trans
  simp [piece]

private lemma piece_mul_le (q : Finset P) (f : P) {a} (ha : ‖ρ a‖ ≤ 1) :
    piece (ρ := ρ) r q (C a * f) ⊆ piece r q f := by
  rintro x ⟨hx, h⟩
  refine ⟨hx, fun b hb => (h b hb).trans ?_⟩
  rw [map_mul, norm_mul, show eva r x (C a) = ρ a from eval₂_C ..]
  exact mul_le_of_le_one_left (norm_nonneg _) ha

private lemma le_piece_mul (q : Finset P) (f : P) {a} (ha : ‖ρ a‖ = 1) :
    piece (ρ := ρ) r q f ⊆ piece r q (C a * f) := by
  rintro x ⟨hx, h⟩
  refine ⟨hx, fun b hb => (h b hb).trans ?_⟩
  rw [map_mul, norm_mul, show eva r x (C a) = ρ a from eval₂_C .., ha, one_mul]

private lemma piece_matrix (q : Finset P) (f g : P) {a b} (ha : ‖ρ a‖ ≤ 1) (d : ‖ρ a - ρ b‖ = 1) :
    piece (ρ := ρ) r q f ∪ piece r q g ⊆
      piece r q (f + C a * g) ∪ piece r q (f + C b * g) := by
  rw [← map_sub] at d
  have e := le_piece_mul r q g d
  rw [map_sub, sub_mul, ← add_sub_add_left_eq_sub _ _ f] at e
  have sub := e.trans (piece_sub ..)
  refine Set.union_subset ?_ sub
  have e' := piece_sub (ρ := ρ) r q (f + C a * g) (C a * g)
  rw [add_sub_cancel_right] at e'
  exact e'.trans (Set.union_subset Set.subset_union_left ((piece_mul_le _ _ _ ha).trans sub))

variable {μ : Set (G.pt (Sp.pt ρ)) → ℝ} (hm : Mass μ)

include hm

private lemma merge_piece (q : Finset P) (f g : P) {ε : ℝ} (he : 0 < ε) :
    ∃ k, piece (ρ := ρ) r q k ⊆ piece r q f ∪ piece r q g ∧
      μ ((piece r q f ∪ piece r q g) \ piece r q k) < ε := by
  classical
  let bad (a : qbar) : Set Pts :=
    (piece r q f ∪ piece r q g) \ piece r q (f + C a * g)
  obtain ⟨_, ⟨l, hl, rfl⟩, near⟩ := hm.near he
    (fun t => ∃ l : Finset qbar, (∀ a ∈ l, ‖ρ a‖ ≤ 1) ∧ t = ⋃ a ∈ l, bad a)
    ⟨_, ∅, by simp, rfl⟩
  obtain ⟨b, hb, d⟩ := new_residue ρ l hl
  have disj : Disjoint (bad b) (⋃ a ∈ l, bad a) := by
    apply Set.disjoint_left.mpr
    intro x hx hm'
    obtain ⟨a, ha, hx'⟩ := Set.mem_iUnion₂.mp hm'
    exact (piece_matrix r q f g hb (d a ha) hx.1).elim hx.2 hx'.2
  refine ⟨f + C b * g, (piece_add ..).trans
    (Set.union_subset_union_right _ (piece_mul_le _ _ _ hb)), ?_⟩
  specialize near _ ⟨insert b l, by rw [Finset.forall_mem_insert]; exact ⟨hb, hl⟩, rfl⟩
  rw [Finset.set_biUnion_insert, hm.union disj, add_comm] at near
  exact lt_of_add_lt_add_left near

private lemma shrink_region (q l : Finset P) (hq : 1 ∈ q) {ε : ℝ} (he : 0 < ε) :
    ∃ k, piece (ρ := ρ) r q k ⊆ region r q l ∧
      μ (region r q l \ piece r q k) < ε := by
  classical
  induction l using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨0, ?_, by simpa [region, hm.empty]⟩
    rintro x ⟨-, h⟩
    exact False.elim ((not_le.mpr (show (0 : ℝ) < 1 from zero_lt_one)) (by simpa using h 1 hq))
  | insert f l _ ih =>
    rw [show region (ρ := ρ) r q (insert f l) =
      piece r q f ∪ region r q l from Finset.set_biUnion_insert ..]
    obtain ⟨g, sub, h⟩ := ih (half_pos he)
    obtain ⟨k, sub', h'⟩ := merge_piece r hm q f g (half_pos he)
    refine ⟨k, sub'.trans (Set.union_subset_union_right _ sub),
      (hm.sdiff_triangle _ (piece r q f ∪ piece r q g) _).trans_lt ?_⟩
    refine (add_lt_add ((hm.mono ?_).trans_lt h) h').trans_le (add_halves ε).le
    exact fun x hx => ⟨hx.1.resolve_left (fun h => hx.2 (Or.inl h)),
      fun h => hx.2 (Or.inr h)⟩

omit hm
/-! ## Changing chart -/

private lemma eval_eva (x : Pts) (f : P) :
    x.val.eval (r.eval f) = eva r x f := by
  rw [AChart.eval_ev, x.property, Sp.toRingHom_pt]
  rfl

private lemma piece_eq_domain (q : Finset P) (hq : 1 ∈ q) (f : P) :
    ∃ r', piece r q f = unitDomain ρ r' := by
  classical
  let X₀ := G.alg.X
  let inv := X₀.rinv (r.eval f)
  let r₀ := r.principal (r.eval f) (r.reg_eval f)
  let z (g : q) := r.eval g * inv
  have reg (g) : X₀.RegOn r₀.U (z g) :=
    fun x hx => (r.reg_eval _ x hx.1).mul (r₀.reg (none : Option r.I) _ hx)
  refine ⟨r₀.more z reg, ?_⟩
  ext x
  have i : ‖x.val.eval inv‖ = ‖eva r x f‖⁻¹ := by
    rw [Scheme.pt.eval_rinv, norm_inv, eval_eva]
  have e (g) : ‖x.val.eval (z g)‖ = ‖eva r x g‖ / ‖eva r x f‖ := by
    rw [map_mul, eval_eva, norm_mul, i, div_eq_mul_inv]
  have pos (h : x.val.support ∈ r.U) :
      x.val.support ∈ X₀.unitOpen (r.eval f) ↔ 0 < ‖eva r x f‖ := by
    rw [(r.reg_eval f _ h).mem_unitOpen, norm_pos_iff, ← isUnit_iff_ne_zero,
      ← eval_eva, Scheme.pt.eval_def, isUnit_map_iff]
  constructor
  · rintro ⟨⟨hx, h⟩, hf⟩
    have one : 1 ≤ ‖eva r x f‖ := by simpa using hf 1 hq
    have pf := zero_lt_one.trans_le one
    refine ⟨⟨hx, (pos hx).mpr pf⟩, ?_⟩
    rintro ((_ | j) | g)
    · exact i.le.trans (inv_le_one_of_one_le₀ one)
    · exact h j
    · exact (e g).le.trans ((div_le_one pf).mpr (hf g g.property))
  · rintro ⟨⟨hx, hm⟩, h⟩
    refine ⟨⟨hx, fun j => h (Sum.inl (some j))⟩, fun g hg => ?_⟩
    exact (div_le_one ((pos hx).mp hm)).mp
      ((e ⟨g, hg⟩).ge.trans (h (Sum.inr ⟨g, hg⟩)))

include hm

theorem merge_rational (d : Finset (Set Pts)) (hd : ∀ S ∈ d, isRational r S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r', unitDomain ρ r' ⊆ (⋃ S ∈ d, S) ∧
      μ ((⋃ S ∈ d, S) \ unitDomain ρ r') < ε := by
  obtain ⟨q, l, hq, e⟩ := rational_biUnion r d hd
  rw [e]
  obtain ⟨f, hf⟩ := shrink_region r hm q l hq he
  obtain ⟨r', e'⟩ := piece_eq_domain (ρ := ρ) r q hq f
  exact ⟨r', e' ▸ hf⟩

omit hm

lemma isRational.subset_domain {S : Set Pts} (h : isRational r S) :
    S ⊆ unitDomain ρ r := by
  obtain ⟨_, _, rfl⟩ := h
  exact fun _ hx => hx.1

end OAI.NumberTheory.Transcendence.Exponential.Peak.Dagger
