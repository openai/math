module

public import OAI.NumberTheory.Langlands.Near.Samples.LiftDream

/-!
# Separating an entire orbit at one fiber
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

namespace Samples

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
  {X : Type} {R : Scalars X (Cp p)}
  {H : Type} [Group H] [TopologicalSpace H]
  (S : Samples R H)

def Sticky (r : ℝ) (x : X) (h k : H) : Prop :=
  ∀ f ∈ S.A, ‖f‖ ≤ 1 → ‖f (x,h) - f (x,k)‖ ≤ r

def Slick (r : ℝ) (x : X) : Prop := ∀ h k, S.Sticky r x h k → h = k

lemma Sticky.move {r : ℝ} {x : X} {h k : H}
    (hs : S.Sticky r x h k) (g : H) : S.Sticky r x (h*g) (k*g) :=
  fun f hf hn => hs (deck g f) (S.move _ hf) (by rwa [norm_deck])

lemma Sticky.symm {r : ℝ} {x : X} {h k : H}
    (hs : S.Sticky r x h k) : S.Sticky r x k h :=
  fun _ hf hn => (norm_sub_rev ..).trans_le (hs _ hf hn)

private def patch {r : ℝ} (hr : 0 < r) (x : X) : Subgroup H where
  carrier := {k | S.Sticky r x k 1}
  one_mem' := fun _ _ _ => by simpa using hr.le
  mul_mem' {h k} hh hk := by
    have t := Sticky.move S hh k
    rw [one_mul] at t
    exact fun f m b => NA.sub_trans_le (t f m b) (hk f m b)
  inv_mem' {k} h := by
    simpa using Sticky.move S (Sticky.symm S h) k⁻¹

lemma Almost.slick [Fintype H] [DecidableEq H] {S : Samples R H} (a : S.Almost)
    {r : ℝ} (pos : 0 < r) (lt : r < 1) (x : X) : S.Slick r x := by
  obtain ⟨v,hv,h⟩ := exists_between ((one_lt_inv₀ pos).mpr lt)
  have rv : r*v < 1 := by rwa [inv_eq_one_div, lt_div_iff₀' pos] at h
  obtain ⟨d⟩ := a v hv
  intro i j s
  by_contra ne
  have e : ∑ k, (d.f k (x,i) - d.f k (x,j)) * d.g k (x,i) = 1 := by
    simp [sub_mul, Finset.sum_sub_distrib, d.dual.entry, Ne.symm ne]
  apply lt_irrefl (1:ℝ)
  calc
    _ = ‖(1:Cp p)‖ := norm_one.symm
    _ < 1 := by
      rw [← e]
      refine NA.sum_lt zero_lt_one fun k _ => ?_
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul
        (s _ (d.f_mem _) (d.forward _)) ((Row.le ..).trans (d.back _))
        (norm_nonneg _) pos.le) rv

variable [Finite H] [DiscreteTopology H] {Q : Type} [Group Q] [TopologicalSpace Q]
  [DiscreteTopology Q] (π : H →* Q) (surj : Function.Surjective π)

abbrev shadow (surj : Function.Surjective π) : Samples R Q :=
  S.quotient π continuous_of_discreteTopology surj

private lemma all_sticky {r : ℝ} (hr : 0 < r) (x : X)
    (down : (S.shadow π surj).Slick r x)
    (bad : ¬ S.Slick r x) (card : Nat.card π.ker = p) :
    ∀ i j, π i = π j → S.Sticky r x i j := by
  have le : S.patch hr x ≤ π.ker := by
    intro i hi
    change S.Sticky r x i 1 at hi
    change π i = 1
    rw [← map_one π]
    exact down _ _ (fun f m b => hi (infl π f) m (by rwa [norm_infl surj]))
  have ne : S.patch hr x ≠ ⊥ := by
    intro h
    apply bad
    intro i j s
    have t := Sticky.move S s j⁻¹
    rw [mul_inv_cancel] at t
    change i*j⁻¹ ∈ S.patch hr x at t
    rw [h] at t
    exact mul_inv_eq_one.mp t
  have dvd := Subgroup.card_dvd_of_le le
  rw [card, Nat.dvd_prime Fact.out] at dvd
  have eq := dvd.resolve_left (Ne.symm ((Subgroup.one_lt_card_iff_ne_bot _).mpr ne).ne)
  have same := Subgroup.eq_of_le_of_card_ge le (by rw [eq,card])
  intro i j hij
  have t : i*j⁻¹ ∈ S.patch hr x := by simp [same,hij]
  simpa using Sticky.move S t j

variable [Nonempty X]

private lemma orbit {r : ℝ} (hr : 0 < r)
    (all : ∀ x i j, π i = π j → S.Sticky r x i j) (card : Nat.card π.ker = p)
    {f} (hf : f ∈ S.A) (hn : ‖f‖ ≤ 1) :
    ∃ a ∈ (S.shadow π surj).A, ‖a‖ ≤ 1 ∧ ‖f ^ p - infl π a‖ ≤ r := by
  classical
  let : Fintype π.ker := Fintype.ofFinite _
  let g (i : π.ker) := deck i.val f
  have gn (i) : ‖g i‖ ≤ 1 := by simpa [g,norm_deck] using hn
  have near (i) : ‖f - g i‖ ≤ r := by
    refine Row.bound' fun ⟨x,j⟩ => all x j (j*i) ?_ f hf hn
    rw [map_mul, show π i = 1 from i.property, mul_one]
  have inv (i : H) (hi : π i = 1) : deck i (∏ k, g k) = ∏ k, g k := by
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨i,hi⟩:π.ker)) _ _ (fun k => (deck_mul ..).symm)
  obtain ⟨a,e⟩ := down_infl surj inv
  refine ⟨a, show infl π a ∈ S.A from e.symm ▸ S.A.prod_mem (fun i _ => S.move i.val hf),
    ?_, ?_⟩
  · rw [← norm_infl surj,e]; exact tidy_prod _ _ (fun i _ => gn i)
  · rw [e]
    convert prod_gap Finset.univ (fun _ => f) g (fun _ _ => hn) (fun i _ => gn i)
      hr.le (fun i _ => near i) using 2
    simp only [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card]

open Filter Topology

private lemma impossible (card : Nat.card π.ker = p)
    {z : Cp p} (pos : 0 < ‖z‖) (lt : ‖z‖ < 1)
    (close : ∀ f ∈ S.A, ‖f‖ ≤ 1 → ∃ g ∈ (S.shadow π surj).A, ‖f - infl π g‖ ≤ ‖z‖) :
    False := by
  have : Nontrivial π.ker := by
    rw [← Finite.one_lt_card_iff_nontrivial,card]
    exact (Fact.out (p:=p.Prime)).one_lt
  obtain ⟨k,ne⟩ := exists_ne (1 : π.ker)
  obtain ⟨x⟩ := ‹Nonempty X›
  have n (m : ℕ) : S.Sticky (‖z‖ ^ m) x k 1 := by
    induction m with
    | zero =>
      rw [pow_zero]
      intro f _ b
      exact NA.sub_le ((Row.le ..).trans b) ((Row.le ..).trans b)
    | succ m ih =>
      intro f hf b
      obtain ⟨g,hg,h⟩ := close f hf b
      have norm : ‖z⁻¹ • (f - infl π g)‖ ≤ 1 := by
        rwa [norm_smul,norm_inv, inv_mul_le_iff₀ pos, mul_one]
      have t := ih _ (S.A.smul_mem (sub_mem hf hg) _) norm
      simp [← mul_sub, show π k = 1 from k.property] at t
      rw [pow_succ']
      exact (inv_mul_le_iff₀ pos).mp t
  obtain ⟨f,hf,sep⟩ := S.sep x (show (k:H) ≠ 1 from fun eq => ne (Subtype.ext eq))
  obtain ⟨c,hc,_⟩ := DenselyNormedField.lt_norm_lt (α := Cp p) ‖f‖ _ (norm_nonneg _)
    (lt_add_one _)
  have pc := (norm_nonneg _).trans_lt hc
  have norm : ‖c⁻¹ • f‖ ≤ 1 := by
    rw [norm_smul,norm_inv, inv_mul_le_iff₀ pc, mul_one]
    exact hc.le
  have t := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt)
    (Eventually.of_forall fun m => n m _ (S.A.smul_mem hf _) norm)
  rw [norm_le_zero_iff, sub_eq_zero, Row.smul_apply, Row.smul_apply, smul_eq_mul, smul_eq_mul] at t
  exact sep (mul_left_cancel₀ (inv_ne_zero (norm_pos_iff.mp pc)) t)

lemma exists_slick [Fintype Q] [DecidableEq Q] (card : Nat.card π.ker = p)
    (almost : (S.shadow π surj).Almost) (roots : Roots p R (err p))
    {r : ℝ} (pos : 0 < r) (lt : r < 1) :
    ∃ x, S.Slick r x := by
  by_contra! bad
  have all := fun x =>
    all_sticky S π surj pos x (almost.slick pos lt _) (bad x) card
  obtain ⟨z,zp,zl,good⟩ := near_one p (P := fun t => max r (err p) < t^p)
    (((continuous_id.pow _).tendsto _).eventually (lt_mem_nhds (by
      simpa using max_lt lt (err_small p))))
  obtain ⟨zr,ze⟩ := max_lt_iff.mp good
  have rt := almost.roots roots ze (pow_le_one₀ zp.le zl.le)
  apply impossible S π surj card zp zl
  intro f hf hn
  obtain ⟨a,ha,an,e⟩ := orbit S π surj pos all card hf hn
  obtain ⟨g,hg,gn,gap⟩ := rt a ha an
  refine ⟨g,hg, Row.root_gap p hn (by rwa [norm_infl surj]) zp.le ze.le ?_⟩
  apply NA.sub_trans_le (e.trans zr.le)
  rwa [← map_pow, ← map_sub, norm_infl surj]

end Samples
end OAI.NumberTheory.Langlands.Near
