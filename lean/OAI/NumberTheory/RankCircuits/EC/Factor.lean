module
public import OAI.NumberTheory.RankCircuits.EC.Division

/-!
# Factorization of unary theta sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Topology

namespace Theta

variable {T : Theta} {d : ℤ} {z : Z} {f : Z → ℂ}

lemma Hol.ana_plain {x} (h : T.Hol 0 0 f x) :
    AnalyticAt ℂ (f ∘ T.chart.symm) (T.chart x) := by
  have a := h.ana.comp_of_eq (f := fun t ↦ t - T.chart x)
    (analyticAt_id.sub analyticAt_const) (sub_self _)
  simpa [Function.comp_def,trace,changeAt] using a

lemma Sec.entire (hf : T.Sec 0 0 f) : Differentiable ℂ (f ∘ T.chart.symm) := by
  intro t
  obtain ⟨x,rfl⟩ := T.chart.surjective t
  exact (hf.hol x).ana_plain.differentiableAt

lemma Sec.constant (hf : T.Sec 0 0 f) (x y) : f x = f y := by
  have c : Continuous f := by
    simpa [Function.comp_def] using hf.entire.continuous.comp T.chart.continuous
  have b : Bornology.IsBounded (Set.range (f ∘ T.chart.symm)) := by
    refine ((isCompact_closedBall 0 (1/2)).image c).isBounded.subset ?_
    rintro _ ⟨t,rfl⟩
    let p := pr (T.chart.symm t)
    exact ⟨p.up, by simpa using p.norm_le, by simpa using hf.per.congr (pr_up p)⟩
  simpa using hf.entire.apply_eq_apply_of_bounded b (T.chart x) (T.chart y)

lemma Sec.zero_of_negative (hf : T.Sec d z f) (hd : d < 0) (x) : f x = 0 := by
  let n := (-d-1).toNat
  let g := fun y ↦ f y * T.psi (-z) y * T.psi 0 y ^ n
  have hg : T.Sec 0 0 g :=
    ((hf.mul (T.sec_psi _)).mul ((T.sec_psi _).pow n)).adjust (by omega) (by simp)
  refine (hf.hol x).eq ((T.sec_zero d z).hol x) ?_
  filter_upwards [T.eventually_psi_ne (-z) x, T.eventually_psi_ne 0 x] with y h1 h2
  have e : g y = 0 := by
    rw [hg.constant y z]
    have : T.psi (-z) z = 0 := by simp
    simp [g,this]
  exact (mul_eq_zero_iff_right h1).mp
    ((mul_eq_zero_iff_right (pow_ne_zero n h2)).mp e)

lemma Sec.exists_zero (hf : T.Sec d z f) (hd : 0 < d) : ∃ x, f x = 0 := by
  by_contra! h
  exact one_div_ne_zero (h 0)
    (((T.sec_const 1).div hf h).zero_of_negative (by omega) 0)

lemma Sec.zero_of_many (hf : T.Sec d z f) (s : Finset Pt)
    (hm : ∀ x, pr x ∈ s → f x = 0) (hd : d < s.card) (x) : f x = 0 := by
  classical
  induction s using Finset.induction_on generalizing d z f with
  | empty => exact hf.zero_of_negative (by simpa using hd) x
  | @insert p s hp ih =>
    obtain ⟨v,hv,eq⟩ := hf.divide_psi (a := -p.up) (hm _ (by simp))
    rw [Finset.card_insert_of_notMem hp] at hd
    rw [eq, ih hv _ (by omega), mul_zero]
    intro y hy
    have h := hm y (by simp [hy])
    rw [eq,mul_eq_zero,psi_eq_zero,map_neg,pr_up,←sub_eq_add_neg,sub_eq_zero] at h
    exact h.resolve_left (by rintro rfl; contradiction)

lemma Sec.odd (hf : T.Sec 1 0 f) (x) : f (-x) = -f x := by
  classical
  let i : Grid 2 ↪ Pt := Function.Embedding.subtype _
  let s := (Finset.univ.erase (0 : Grid 2)).map i
  have hs : (1:ℤ) < s.card := by norm_num [s, Grid.card, Finset.card_erase_of_mem]
  apply eq_neg_of_add_eq_zero_left
  refine ((hf.flip.adjust rfl (neg_zero)).add hf).zero_of_many s ?_ hs x
  intro y hy
  obtain ⟨p,hp,e⟩ := Finset.mem_map.mp hy
  change (p : Pt) = pr y at e
  have eq : pr (-y) = pr y := by
    have := p.val_killed
    rw [e,two_smul] at this
    rw [map_neg, neg_eq_iff_add_eq_zero]
    exact this
  have ne : T.sigma y ≠ 0 := by
    rw [Ne,sigma_eq_zero,←e]
    exact fun h ↦ (Finset.mem_erase.mp hp).1 (Subtype.ext h)
  have m := T.sec_sigma.per.congr eq
  rw [sigma_neg,←neg_one_mul, mul_left_inj' ne] at m
  rw [hf.per.congr eq, ←m, neg_one_mul, neg_add_cancel]

lemma Sec.zero_of_one (hf : T.Sec 1 z f) : f (-z) = 0 := by
  have e := ((hf.translate (-z)).adjust rfl (by simp)).odd 0
  simp at e
  linear_combination (norm := ring) e / 2

lemma Sec.factor_one (hf : T.Sec 1 z f) :
    ∃ c : ℂ, ∀ x, f x = c * T.psi z x := by
  obtain ⟨v,hv,eq⟩ := hf.divide_psi hf.zero_of_one
  rw [sub_self,sub_self] at hv
  exact ⟨v 0, fun x ↦ by rw [eq,hv.constant x 0,mul_comm]⟩

lemma Sec.zero_of_nonperiod (hf : T.Sec 0 z f) (hz : pr z ≠ 0) (x) : f x = 0 := by
  have a := ((hf.mul (T.sec_psi (-x-z))).adjust
    (zero_add 1) (add_sub_cancel z (-x))).zero_of_one
  rw [neg_neg,mul_eq_zero,psi_eq_zero,map_sub,map_neg,
    ←add_sub_assoc,add_neg_cancel,zero_sub,neg_eq_zero] at a
  exact a.resolve_right hz

lemma Sec.phase_of_zero (hf : T.Sec 0 z f) (x) :
    f x = f 0 * phase z x ^ 2 := by
  by_cases hz : pr z = 0
  · have h := ((hf.div (T.sec_phase_sq hz) (by simp)).adjust
      (sub_self _) (sub_self _)).constant x 0
    simpa using (div_eq_iff (by simp)).mp h
  · rw [hf.zero_of_nonperiod hz x,hf.zero_of_nonperiod hz 0,zero_mul]

lemma Sec.factor_pos {n : ℕ} (hf : T.Sec n z f) (hn : 0 < n) :
    ∃ (a : Fin n → Z) (c : ℂ), ∑ i, a i = z ∧
      ∀ x, f x = c * ∏ i, T.psi (a i) x := by
  induction n,hn using Nat.le_induction generalizing z f with
  | base =>
    rw [Nat.cast_one] at hf
    obtain ⟨c,e⟩ := hf.factor_one
    exact ⟨fun _ ↦ z, c, by simp, fun x ↦ by simp [e]⟩
  | succ n hn ih =>
    obtain ⟨y,hy⟩ := hf.exists_zero (by omega)
    obtain ⟨v,hv,e⟩ := hf.divide_psi (a := -y) (by simpa)
    rw [Nat.cast_succ,add_sub_cancel_right] at hv
    obtain ⟨a,c,hz,ev⟩ := ih hv
    refine ⟨Fin.cons (-y) a, c, ?_, fun x ↦ ?_⟩
    · simp [Fin.sum_univ_succ,hz]
    · simp [Fin.prod_univ_succ,e,ev,mul_left_comm]

/-- Uniform factorization for nonzero sections. -/
lemma Sec.factor (hf : T.Sec d z f) (ne : f ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → Z) (l : Z) (c : ℂ),
      d = n ∧ pr l = 0 ∧ l + ∑ i, a i = z ∧ c ≠ 0 ∧
      ∀ x, f x = c * phase l x ^ 2 * ∏ i, T.psi (a i) x := by
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · exact (ne (funext (hf.zero_of_negative hd))).elim
  · have hz : pr z = 0 := by
      by_contra h; exact ne (funext (hf.zero_of_nonperiod h))
    refine ⟨0, Fin.elim0, z, f 0, rfl, hz, by simp, ?_, by simpa using hf.phase_of_zero⟩
    intro e; exact ne (funext fun x ↦ by rw [hf.phase_of_zero x,e]; simp)
  · lift d to ℕ using hd.le
    obtain ⟨a,c,hz,eq⟩ := hf.factor_pos (by omega)
    refine ⟨d,a,0,c,rfl,map_zero _,by rwa [zero_add],?_,by simpa⟩
    rintro rfl
    exact ne (funext fun x ↦ by rw [eq]; simp)

lemma Sec.ext_finset (hf : T.Sec d z f) {g} (hg : T.Sec d z g) (s : Finset Pt)
    (hd : d < s.card) (h : ∀ p ∈ s, ∃ y, pr y = p ∧ f y = g y) : f = g := by
  funext x
  refine sub_eq_zero.mp ((hf.sub hg).zero_of_many s ?_ hd x)
  intro y hy
  obtain ⟨a,e,h⟩ := h _ hy
  exact ((hf.sub hg).per.zero_iff e).mp (sub_eq_zero.mpr h)

end Theta

/-- Generic point on the cover: avoiding any finite subset of Pt. -/
def generic : Filter Z := comap pr cofinite

lemma generic_ne (p : Pt) : ∀ᶠ x in generic, pr x ≠ p :=
  tendsto_comap.eventually (eventually_cofinite_ne p)

lemma punctured_le_generic (x) : 𝓝[≠] x ≤ generic := by
  rw [generic, ←tendsto_iff_comap]
  exact le_cofinite_iff_eventually_ne.mpr (eventually_pr_ne x)

instance : generic.NeBot := NeBot.mono inferInstance (punctured_le_generic 0)

lemma generic_psi_ne (T : Theta) (a) : ∀ᶠ x in generic, T.psi a x ≠ 0 :=
  (generic_ne (-pr a)).mono fun x hx e ↦ hx
    (eq_neg_of_add_eq_zero_left ((T.psi_eq_zero a x).mp e))

lemma Theta.Sec.generic_ne {T : Theta} {d z f} (hf : T.Sec d z f) (ne : f ≠ 0) :
    ∀ᶠ x in generic, f x ≠ 0 := by
  obtain ⟨n,a,l,c,_,_,_,hc,e⟩ := hf.factor ne
  filter_upwards [eventually_all.mpr (fun i ↦ generic_psi_ne T (a i))] with x hx
  rw [e]
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ (phase.ne_zero _ _)))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i)

lemma Theta.Sec.ext_generic {T : Theta} {d z f g} (hf : T.Sec d z f) (hg : T.Sec d z g)
    (h : f =ᶠ[generic] g) : f = g :=
  funext fun x ↦ (hf.hol x).eq (hg.hol x) (h.filter_mono (punctured_le_generic x))

end OAI.NumberTheory.RankCircuits.EC
