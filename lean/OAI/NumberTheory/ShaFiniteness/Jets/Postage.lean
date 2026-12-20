module
public import OAI.NumberTheory.ShaFiniteness.Jets.Forward
public import OAI.NumberTheory.ShaFiniteness.Jets.TransferBound
public import OAI.NumberTheory.ShaFiniteness.Jets.Paid

/-!
## Sharp and coarse heights of a term

The sharp bound is for the center operator and uses the height of
the site (in particular the dependence is quadratic in grid level
with a coefficient proportional to that height). The coarse bound
for the path is also linear in jet lengths, but has constants which
could depend arbitrarily on the path and site.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Real Classical

def allowanceBase (E : Geo) (d : ℕ) (P : Pt) :=
  3 * asum (fun w => log (E.slack w)) + 2 * log d + (d:ℝ)^2 * height E P

namespace Fixture.Site

variable {E : Geo} {K : Amb} [NumberField K] [IsGalois ℚ K]
  {u : Param} {A : Arena E u K} {d j : ℕ} [NeZero d] {F : Fixture A d}
  {P : Pt} (hp : F.Site P) (hj : Dyad j)

include hp

lemma fees :
    ∃ f, WFinite f ∧ asum f = allowanceBase E d P ∧
      ∀ w, (F.packet hj).Budget w P (exp (f w)) := by
  have ha := (F.packet hj).nonzero
  let α := (F.packet hj).α
  have ht : IsOfFinAddOrder α := F.tors.nsmul
  have hz := Defined.algebraic K hp.point
  have hd : (d:ℂ) ∈ alg := natCast_mem _ _
  have hf := (WFinite.log_slack E).const_mul 3
  have h' := WFinite.log_green (add_mem (Defined.algebraic K F.mem) (nsmul_mem hz d))
  refine ⟨_, ((((hf.add ((WFinite.winf (log d)).const_mul 2)).sub
    (WFinite.log_v hd)).sub (WFinite.log_green (algebraic_of_tors E ht))).sub h'), ?_, ?_⟩
  · rw [asum_sub,asum_sub,asum_sub,asum_add,asum_const_mul,asum_const_mul,asum_winf,
      asum_log_v hd,sub_zero,sub_eq_add_neg _ (asum _), ← height,
      sub_eq_add_neg, ← height, height_tors E ht, add_zero, add_comm F.b,
      height_add_tors (nsmul_mem hz d) F.tors,height_nsmul _ hz]
    rfl
  intro w
  have ae : α ≠ 0 := ha
  have pe := hp.avoids.ne
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have loss : exp (winf (log d) w) = w.loss d := by
    cases w
    · exact exp_log (by mist only [d1])
    · exact exp_zero
  have le : w.v d ≤ w.loss d := by
    cases w
    · simp [World.inf_nat]
    · mist only
  rw [exp_sub,exp_sub,exp_sub,exp_add,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
    show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, exp_nat_mul,exp_nat_mul,loss,
    exp_log (by mist only),exp_log (w.v.pos (NeZero.ne (d:ℂ))),
    green,ite_eq_right ae,exp_log (E.delta_pos w ae),
    green,ite_eq_right pe,exp_log (E.delta_pos w pe)]
  constructor
  case' site => change 1 ≤ E.rho w (F.b + d • P) * _
  all_goals mist only [E.delta_compare w α,E.delta_compare w (F.b + d • P),
    E.delta_pos w ae,E.delta_pos w pe,d1,le,w.v.pos (NeZero.ne (d:ℂ))]

include hj in
lemma stem_tag :
    Tag (F.stem P j) (j * (650 * allowanceBase E d P)) := by
  obtain ⟨f,hf,eq,h⟩ := hp.fees hj
  refine ⟨_,(hf.const_mul 650).const_mul j,
    fun w => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (one_le_exp_iff.mp (h w).one)), by rw [asum_const_mul,asum_const_mul,eq], ?_⟩
  intro w x y
  simpa [hp.stem_copy hj x y, ← exp_nat_mul] using (h w).bound x y

lemma forward_tag (a : Option (Arc E K)) :
    ∃ c : ℝ, ∀ {j}, Dyad j → ∀ k,
      Tag (F.forward P a j k) (((j+k:ℕ):ℝ) * c) := by
  obtain ⟨g,hg,hg0,r⟩ := Postage.extract (Postage.funded a)
  refine ⟨650 * (allowanceBase E d P + asum g), ?_⟩
  intro j hj k
  obtain ⟨f,hf,eq,h⟩ := hp.fees hj
  have f0 w := one_le_exp_iff.mp (h w).one
  have g0 w := one_le_exp_iff.mp ((E.one_le_slack w).trans (hg0 w))
  refine ⟨_,((hf.add hg).const_mul 650).const_mul ((j+k:ℕ):ℝ), fun w =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (f0 w) (g0 w))),
    by rw [asum_const_mul,asum_const_mul,asum_add,eq], ?_⟩
  intro w i i'
  rw [hp.forward_copy a hj k i i',Jet.flat_coeff]
  split
  · have b := (h w).mono (exp_le_exp.mpr (le_add_of_nonneg_right (g0 w)))
    let x : Stamp E := ⟨w,_,b.slack⟩
    have rx : x.Funded a := r x (exp_le_exp.mpr (le_add_of_nonneg_left (f0 w)))
    have hf' := b.function i.1 i'.1
    rw [← pow_mul] at hf'
    rw [spray,Packet.transfer_eq _ b.clear,show (650:ℝ) = ((650:ℕ):ℝ) by norm_num,
      exp_nat_mul, exp_nat_mul, ← pow_mul]
    exact (rx hf' _).inc (by omega)
  · rw [map_zero]; exact exp_nonneg _

end Fixture.Site
end OAI.NumberTheory.ShaFiniteness.Jets
