module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Glass

/-!
# Shell ceiling by a query
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
  {A D : Node p} {k l : ℕ} {R : ℝ} {f g : Image}

open Set

namespace Shell

variable (p)

def cut (l : ℕ) (s : ℝ) := Real.exp (-s) * (p:ℝ)^l
def cell (s a : ℝ) := slab (Ico s (s+Real.log p)) (fun _ => a)
def score (s a : ℝ) := a * Real.exp (-(s+Real.log p))
def req (s a : ℝ) := sharp (fun _ => 2*a) (score p s a)
def q (l : ℕ) (s a : ℝ) : Fin l → Image := film p (cut p l s) (req p s a)

omit [Fact p.Prime] in
lemma cell_scale (s a t : ℝ) : t • cell p s a = cell p s (t*a) := by
  ext; simp [cell,slab,Set.indicator]

omit [Fact p.Prime] in
lemma q_scale (l s a) {t : ℝ} (ht : 0 ≤ t) : t • q p l s a = q p l s (t*a) := by
  ext
  simp only [q,film,Pi.smul_apply,lit_apply,smul_eq_mul]
  split
  · rw [mul_max_of_nonneg _ _ ht,mul_zero]
    congr 1
    simp only [spread,slide,req,sharp,Pi.sub_apply,rate,score]; ring
  · exact mul_zero t

lemma positive : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
lemma two : 2 ≤ (p:ℝ) := by exact_mod_cast (Nat.Prime.two_le Fact.out : 2 ≤ p)

lemma cut_pos (l s) : 0 < cut p l s := mul_pos (Real.exp_pos _) (pow_pos (positive p) _)

variable {s a : ℝ}

lemma limit_height (hA : A.n = 1)
    (he : a * Real.exp (-s) * (p:ℝ)^l ≤ Real.log p/2) :
    a * Real.exp (-s) ≤ purse A l := by
  rw [purse,hA,Nat.cast_one,one_mul,stackBudget,le_div_iff₀ (pow_pos (positive p) _)]
  exact he.trans ((half_le_self (logp p).le).trans
    (le_mul_of_one_le_left (logp p).le (by linarith [two p])))

variable {p}

lemma hot (hw : (l + 2 : ℝ) * Real.log p ≤ A.s.width) (ha : 0 < a) (s) :
    Hub.Hot A (cut p l s) (fun _ => 2*a) (2*a) (score p s a) := by
  refine ⟨cut_pos .., .const _, by positivity, fun _ _ => le_rfl,
    Nat.one_le_cast.mpr Nat.card_pos, ?_⟩
  have w : (2:ℝ) * p^l * p ≤ Nat.card A.s.residue := by
    rw [Sample.width,Real.le_log_iff_exp_le (Nat.cast_pos.mpr Nat.card_pos),add_mul,
      Real.exp_add,Real.exp_nat_mul, two_mul,Real.exp_add,Real.exp_log (positive p)] at hw
    refine le_trans ?_ hw
    rw [← mul_assoc, mul_comm (2:ℝ)]
    gcongr; exact two p
  rw [score,cut,neg_add,Real.exp_add,Real.exp_neg (Real.log p),Real.exp_log (positive p),
    ← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by positivity))
  apply le_of_eq
  have := positive p
  field_simp

lemma cover (hf : Frame f) (h : InBand f (Icc s (s+Real.log p)))
    (ha : 0 ≤ a) (k : TopLE f a) :
    CompleteFilm p l (cut p l s) f ∧ f ≤ᵐ[rays] req p s a ⊔ 0 := by
  constructor
  · intro i
    filter_upwards [ae_back (-(fee p i)) h,(hf.slide (-(fee p i))).nonneg] with x b n
    rw [film,lit_apply,spread,max_eq_left n]
    split
    · rfl
    rename_i e
    symm; by_contra v
    have t := (b v).1
    change s ≤ x.2 - -(fee p i) at t
    apply e
    have z := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr i.isLt.le) (logp p).le
    rw [cut,← Real.exp_log (positive p),← Real.exp_nat_mul,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by unfold fee at t; linarith)
  filter_upwards [h,k] with x b k
  by_cases n : f x = 0
  · rw [n]; exact le_sup_right
  have z := (div_le_iff₀ (radius_pos x)).mpr
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (b n).2)) ha)
  refine le_sup_of_le_left (k.trans ?_)
  change a ≤ 2*a - score p s a / radius x
  rw [score]; linarith

variable [EmMetricTheorem] (H)

lemma bound (hA : A.n = 1) (hw : (l + 2 : ℝ) * Real.log p ≤ A.s.width)
    (ha : 0 ≤ a) (he : a * Real.exp (-s) * (p:ℝ)^l ≤ Real.log p/2) :
    (∀ i, OFit .base A.s (q p l s a i) ∧ TopLE (q p l s a i) (2*a)) ∧
    ∃ z, H.display A l (cell p s a) ≤ z ∧ z ≤ Em.c _ _ (2*a) ∧
      (z.state = plait p (fun i => H.q A (q p l s a i)) ∨
        z = floorQ ∧ q p l s a = 0) := by
  have n : Narrow A.s.width (Icc s (s+Real.log p)) :=
    ⟨s,Icc_subset_Icc_right (add_le_add le_rfl A.s.log_le_width)⟩
  have m : Mask (cell p s a) (Icc s (s+Real.log p)) :=
    (mask_slab ⟨_,Ico_subset_Icc_self⟩ measurableSet_Ico
      (reg_const a) (.of_forall fun _ => ha)).widen Ico_subset_Icc_self
  have t : TopLE (cell p s a) a := topLE_slab _ ha (.of_forall fun _ => le_rfl)
  have b : EnergyLE (cell p s a) (purse A l) := by
    filter_upwards [m.band,t] with x u v
    by_cases z : cell p s a x = 0
    · rw [z,mul_zero]; exact purse_nonneg ..
    rw [mul_comm]
    exact (mul_le_mul v (Real.exp_le_exp.mpr (neg_le_neg (u z).1)) (radius_pos x).le ha).trans
      (limit_height p hA he)
  rcases ha.eq_or_lt with e|pos
  · subst a
    have z : q p l s 0 = 0 := by simpa using (q_scale p l s 0 (le_refl 0)).symm
    refine ⟨?_,floorQ,(H.works _ _).ceiling (.of_mask m n fun _ => b) le_rfl t,
      by rw [mul_zero]; exact le_rfl,Or.inr ⟨rfl,z⟩⟩
    rw [z,mul_zero]
    exact fun _ => ⟨fits_zero (depthBudget_nonneg ..), .of_forall fun _ => le_rfl⟩
  have h := hot hw pos s
  have v : Hub.Valid H A (cut p l s) (req p s a) :=
    H.valid h (by rw [cut,depthBudget,hA,Nat.cast_one]; linarith)
  have cap i : TopLE (lit p (cut p l s) (req p s a) i) (2*a) := by
    rw [req,lit_sharp]
    exact (Hub.hot_spread h i).top
  refine ⟨fun i => ⟨v.fit i,cap i⟩,H.query A l (cut p l s) (req p s a),?_,?_,
    Or.inl (v.weave _).state⟩
  · obtain ⟨_,k,w⟩ := density m.toFrame ha (purse_nonneg ..) t b m.band
    have pf i := ProperTent.mk (A := A) (l := l) (k i).1
      (.of_mask (k i).2.1 n (fun _ => (k i).2.2.2))
    refine le_of_tendsto' (H.display_limit w pf) fun i => ?_
    obtain ⟨c,le⟩ := cover (l := l) (k i).2.1.toFrame (k i).2.1.band ha (k i).2.2.1
    have beam : Beam (req p s a) := .sharp h.pilot h.spos
    obtain ⟨_,e,u,d⟩ := ((ev_edge A).and ((H.ev_valid h.rpos beam).and
      (H.ceiling (pf i) beam h.rpos c le))).exists
    exact (v.rises u e).reflect (d e) (v.sheet l).floor le_rfl
  · rw [← B.shade_const]
    exact v.shade (.const _) (fun i => cap i) (.of_forall fun _ => h.pos.le)

end Shell
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
