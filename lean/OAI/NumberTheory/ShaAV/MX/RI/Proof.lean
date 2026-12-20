module
public import OAI.NumberTheory.ShaAV.MX.RI.Kit
public import OAI.NumberTheory.ShaAV.MX.GridRI.Kit
public import OAI.NumberTheory.ShaAV.MX.Eval.Kit
public import OAI.NumberTheory.ShaAV.MX.Path.Kit
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.MX.Eval.Short
import OAI.NumberTheory.ShaAV.MX.RI.Tweak


namespace SAV.MX

open RI OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter

variable [NNData]

private lemma degree_bound (X : AV) {T N m n : ℕ}
    (ht : 0 < T) (hn : m ≤ n)
    (hN : T * N ≤ (T-1) * X.e * (m+n))
    (d : Taylor.idx X.wt N) :
    d.val.degree ≤ 2 * X.e * n := by
  apply le_trans ((Taylor.degree_le_weight X.wt_pos d.val).trans d.property)
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ ≤ _ := hN
    _ ≤ T * X.e * (n+n) := by gcongr; omega
    _ = _ := by ring

/-- Growth bound for the source evaluations, put in budget format. -/
private lemma eval_cost (X : AV) {T N l m n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (ht : 0 < T) (hn : 4^l*m ≤ n)
    (hN : T * N ≤ (T-1) * X.e * (m+n))
    (d : Taylor.idx X.wt N) :
    b * (l+1) * (4^l*m + n + d.val.degree) ≤
      (b * (2 + 2*X.e)) * (T^4 + l + 1) * n := by
  have hm : m ≤ n := (Nat.le_mul_of_pos_left m (by positivity)).trans hn
  have h₁ : (4 : ℝ)^l * m ≤ n := by exact_mod_cast hn
  have h₂ : (d.val.degree : ℝ) ≤ 2 * X.e * n := by exact_mod_cast degree_bound X ht hm hN d
  calc
    _ ≤ b * (T^4 + l + 1) * (n + n + 2*X.e*n : ℝ) := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ hb
        linarith [show (0:ℝ) ≤ (T:ℝ)^4 by positivity]
      · exact add_le_add (add_le_add h₁ le_rfl) h₂
      · positivity
      · positivity
    _ = _ := by ring

omit [NNData] in
private lemma atom_card (X : AV) {l m n : ℕ} (hn : 4^l*m ≤ n) :
    (Fintype.card (Atom X l m n) : ℝ) ≤ Real.exp ((2 * Fintype.card X.ι) * n) := by
  have h : (Fintype.card X.ι : ℝ) ≤ Real.exp (Fintype.card X.ι) := by
    linarith [Real.add_one_le_exp (Fintype.card X.ι)]
  rw [card_atom, Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hn' : ((4^l*m+n : ℕ) : ℝ) ≤ 2*n := by exact_mod_cast (show 4^l*m+n ≤ 2*n by omega)
  exact (mul_le_mul_of_nonneg_right hn' (by positivity)).trans (le_of_eq (by ring))

public instance riKit [GridRIKit] [EvalKit] [PathKit] [NNTheory] [MetricKit] : RIKit where
  exists_ri X _ _ _ F _ hF := by
    obtain ⟨S₀,hS₀,c₀,hc₀,hgrid⟩ := GridRIKit.exists_ri X F hF
    have hgood := (evalSlack X).cofinite
    rw [eventually_cofinite] at hgood
    let S := S₀ ∪ {p | ¬ ∀ v : Pad p, evalSlack X (.fin v) = 1}
    have hs : S₀ ⊆ S := Set.subset_union_left
    have hev (p : Nat.Primes) (hp : p ∉ S) :
        ∀ v : Pad p, evalSlack X (.fin v) = 1 :=
      by_contra fun h ↦ hp (Or.inr h)
    let c₁ := (evalSlack X).bound * (2 + 2*X.e)
    let c₂ : ℝ := 2 * Fintype.card X.ι
    let C := max (max c₀ c₁) (max c₂ 1)
    have h₀ : c₀ ≤ C := (le_max_left ..).trans (le_max_left ..)
    have h₁ : c₁ ≤ C := (le_max_right ..).trans (le_max_left ..)
    have h₂ : c₂ ≤ C := (le_max_left ..).trans (le_max_right ..)
    have hC : 1 ≤ C := (le_max_right ..).trans (le_max_right ..)
    refine ⟨S,hS₀.union hgood,7*C,by positivity,?_⟩
    intro K _ b hK hb l I _ _ g hi hg hr Z P hZ hz hP hp hrange hnear
    have hx := hF.mono hK
    obtain ⟨m,hm⟩ := hgrid K b hK hb l I g hi hg hr
    obtain ⟨cost,_,hprice⟩ := price_exists K hP
    letI : Fintype Z := hZ.fintype
    have hwide : Wide K P (Fintype.card Z) := by
      intro s
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      simpa only [Spot.w, World.v_fin] using hrange s.p s.mem s.v
    refine ⟨m,fun T hT ↦ ?_⟩
    have thick : 1 ≤ (T^4 + l + 1 : ℝ) := le_add_of_nonneg_left (by positivity)
    filter_upwards [hm T hT, eventually_ge_atTop (4^l*m),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max cost 1))]
      with n h hn hn' N hN
    obtain ⟨hri,hl⟩ := h N hN
    let a := C * (T^4 + l + 1 : ℝ) * n
    have haC : C ≤ C * (T^4 + l + 1 : ℝ) := le_mul_of_one_le_right (by positivity) thick
    have ha : max cost 1 ≤ a :=
      hn'.trans (le_mul_of_one_le_left (by positivity) (hC.trans haC))
    have up {c : ℝ} (hc : c ≤ C) : c * (T^4 + l + 1 : ℝ) * n ≤ a := by
      unfold a
      gcongr
    let E := atomEval X b l m n N g
    have hri' : HasRI (Short K S a) (E 0) :=
      hri.mono (fun _ hs' ↦ (hs'.scale le_rfl hs).mono (up h₀))
    have hk : (Fintype.card (Atom X l m n) : ℝ) ≤ Real.exp a :=
      (atom_card X hn).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (h₂.trans haC) (by positivity)))
    have hA : Affordable K S a (E 0) := by
      intro i j
      unfold E
      rw [atomEval_apply, add_zero]
      exact (hb.short_packet hx hev (hr _) (hg _) _ _).mono
        ((eval_cost X (evalSlack X).bound_pos.le hT hn hN i.2).trans (up h₁))
    have hrz (t : Z) (i) (j) : E t i j ∈ K :=
      hb.packet_mem hx (hx.rat_add (hr i.1) (hz _ t.property)) j i.2.val
    have hl' (t : Z) (p : Nat.Primes) (hmem : p ∈ P) (v : Pad p) :
        IntAt (.fin v) (E t) ∧ HasRI (fun x ↦ (World.fin v).v x ≤ 1) (E t) := by
      have hs' := hp p hmem
      have hnz := hnear p hmem v t t.property
      refine ⟨?_, hl p (fun h ↦ hs' (hs h)) v _ hnz⟩
      exact hb.integral_atomEval (hev p hs' v) hnz hg N
    obtain ⟨R,hR,he,hd⟩ := tweak (fun t : Z ↦ E t) hprice hwide hp
      ((le_max_right ..).trans ha) ((le_max_left ..).trans ha) hk hA hri' hrz hl'
    exact ⟨R,hR.mono (le_of_eq (by unfold a; ring)),he,fun z hz ↦ hd ⟨z,hz⟩⟩

end SAV.MX
