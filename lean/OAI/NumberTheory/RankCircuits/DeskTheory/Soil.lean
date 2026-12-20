module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Sky
public import OAI.NumberTheory.RankCircuits.DeskTheory.InverseSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open NumberField Filter Spectrum
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene} {α β : Type}
variable {p : Nat.Primes}

variable {P : Setup K S} {I J : Type}

namespace Fieldwork


open Real PNT

variable (d : Pitch)

lemma soil_pay (pnt : Basic) (a : Entry K) :
    Tendsto (fun t => exp (-t) * d.bill *
        ∑ p ∈ d.soil a.band t, coin (d.tube (-t)) d.k 1 a p)
      atTop (𝓝 ((a.order:ℝ) * max 0 (a.band.ell - 4*d.η))) := by
  rw [show a.band.ell - 4*d.η = d.ly a.band - d.lx a.band by
    rw [Band.ell_eq,Pitch.lx,Pitch.ly]; ring]
  convert (Reciprocal.tendsto_window pnt _ _).const_mul (a.order:ℝ) using 1
  ext t
  rw [Finset.mul_sum, Reciprocal.window, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [coin,d.cost,mul_div_cancel₀ _ (mul_pos (exp_pos _) d.bill_pos).ne']
  simp [Shadow.toll,logp, div_eq_mul_inv]
  left; ring

variable [Fintype I] {e : I → Entry K}

lemma ell_nonneg (e : I → Entry K) : 0 ≤ ell e :=
  mul_nonneg (wt_pos K).le (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (e i).band.ell_pos.le)

lemma breadth_nonneg (e : I → Entry K) : 0 ≤ breadth e := by
  have := wt_pos K
  unfold breadth
  positivity

lemma floor_le (e : I → Entry K)
    (be : breadth e * d.η ≤ 1) (ee : ell e * d.η ≤ 1) :
    d.bill * (ell e - 6) < wt K *
      ∑ i, ((e i).order:ℝ) * max 0 ((e i).band.ell - 4*d.η) := by
  have b : 1 ≤ d.bill := by unfold Pitch.bill; nlinarith [d.pos]
  calc
    _ < ell e - breadth e * (4*d.η) := by
      linarith [mul_le_mul_of_nonneg_right d.bill_le (ell_nonneg e)]
    _ ≤ _ := by
      rw [ell,breadth,mul_assoc (wt K), ← mul_sub, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (wt_pos K).le
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

lemma soil_palette [PrismAPI] [IsGalois ℚ K] (pnt : Basic) (P : Setup K S)
    (sep : Separate e) (be : breadth e * d.η ≤ 1) (ee : ell e * d.η ≤ 1) :
    ∀ᶠ t in atTop, ∃ σ, Offer P e (d.tube (-t)) σ ((ell e - 6)/exp (-t)) := by
  have lim := (tendsto_finsetSum Finset.univ
    (fun i => fun _ => soil_pay d pnt (e i))).const_mul (wt K)
  filter_upwards [eventually_all.mpr (fun i => d.soil_fits (e i)),
    lim.eventually (le_mem_nhds (floor_le d e be ee))] with t fits paid
  refine palette d.wide sep fits _ ((div_le_iff₀ (exp_pos _)).mpr ?_)
  rw [← Finset.mul_sum] at paid
  apply le_of_mul_le_mul_left _ d.bill_pos
  exact paid.trans (by ring_nf; exact le_rfl)

lemma wt_le_one : wt K ≤ 1 := by
  unfold wt
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))

lemma area (t : ℝ) :
    exp t * (d.tube t).mu = d.η^2 / (1+d.η^2) := by
  rw [Band.mu,d.a,d.b]
  field_simp
  ring

lemma compare {a u w h k x y n : ℝ}
    (ap : 0 < a) (up : 0 ≤ u) (wp : 0 ≤ w) (wl : w ≤ 1)
    (loss : x - y ≤ n * d.η^2)
    (bill : k - h + (-u/a) * (x-y) ≤ n * (d.η^2/a))
    (high : (d.η^2 / (1+d.η^2)) * (w*y) ≤ a*k)
    (nn : 0 ≤ n) :
    w*x ≤ n * ((1+d.η^2)*(u+1) + d.η^2) + a * (h * ((1+d.η^2)/d.η^2)) := by
  rw [div_mul_eq_mul_div,add_div' _ _ _ ap.ne', ← mul_div_assoc] at bill
  have z : (d.η^2 / (1+d.η^2)) * (w*y) ≤ a*h + n*d.η^2*(u+1) := by
    rw [div_le_div_iff_of_pos_right ap] at bill
    linarith only [bill,high,mul_le_mul_of_nonneg_left loss up]
  have change : w * (x-y) ≤ 1 * (n*d.η^2) :=
    (mul_le_mul_of_nonneg_left loss wp).trans
      (mul_le_mul_of_nonneg_right wl (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at z
  have ep := sq_pos_of_pos d.pos
  rw [← mul_div_assoc,← mul_div_assoc,add_div' _ _ _ ep.ne',le_div_iff₀ ep]
  linarith only [z,mul_le_mul_of_nonneg_left change ep.le]

variable [Fintype J] [PrismAPI] [IsGalois ℚ K] [WAPI] [DeskTheory.Laws P]
variable {x : Desk P α} {f : J → α → 𝓞 K}

lemma fresh_tag (pnt : Basic) (inj : Separates f) {b}
    (tag : ∀ j, x.Tag b (f j)) :
    wt K * b.mu * x.e ≤ x.ht := by
  let e : Unit → Entry K := fun _ => ⟨1,b,1⟩
  have s : Separate e := fun _ _ ne => (ne (Subsingleton.elim _ _)).elim
  simpa [mu,e] using high_sep pnt s (x := x) (fun _ j => tag j) inj

lemma harvest (pnt : Basic) (sep : Separate e)
    (vine : Vineyard e x f) (inj : Separates f)
    {B : ℝ} (hB : 0 ≤ B) (width : ∀ j, Width (f j) B)
    (be : breadth e * d.η ≤ 1) (ee : ell e * d.η ≤ 1)
    {w u : ℝ} (hw : 1 ≤ w) (fee : 100 * exp (-w) ≤ d.η^2)
    (up : 0 ≤ u) (room : B - ell e + 6 + w ≤ u) :
    wt K * x.e ≤ Fintype.card J * ((1+d.η^2)*(u+1) + d.η^2) := by
  set target := Fintype.card J * ((1+d.η^2)*(u+1) + d.η^2)
  have lim := (tendsto_exp_neg_atTop_nhds_zero.mul_const
    (x.ht * ((1+d.η^2)/d.η^2))).const_add target
  rw [zero_mul,add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [soil_palette d pnt P sep be ee] with t ht
  obtain ⟨σ,q⟩ := ht
  have rate : -u/exp (-t) ≤ (ell e - 6)/exp (-t) - (B+w)/(d.tube (-t)).a := by
    rw [d.a,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (exp_pos _).le
  obtain ⟨y,m,tag⟩ := q.collection vine hB width hw rate
  refine compare d (y := y.e) (k := y.ht) (exp_pos _) up (wt_pos K).le wt_le_one
    ?_ ?_ ?_ (by positivity)
  · refine m.loss.trans ?_
    rw [Pitch.ell]
    gcongr
    exact d.depth_le
  · refine m.ht.trans ?_
    rw [d.a]
    gcongr
  · have inj' : Separates (fun j => hue σ ∘ f j) :=
      fun _ _ eqn => inj (funext fun j => hue_inj σ (congrFun eqn j))
    rw [← area d (-t),mul_assoc,mul_left_comm _ (wt K),← mul_assoc (wt K)]
    exact mul_le_mul_of_nonneg_left (fresh_tag pnt inj' tag) (exp_pos _).le

omit [PrismAPI] [WAPI] in
lemma log_big {D : ℝ} (hD : 4 ≤ D) : 1/2 ≤ log D := by
  have p : 0 < D := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at h
  linarith [inv_anti₀ (by norm_num) hD]

omit [PrismAPI] [WAPI] in
lemma fee_bound {D : ℝ} (hD : 4 ≤ D) : 100 * exp (-(6*log D)) ≤ (1/D)^2 := by
  have pos : 0 < D := by linarith
  rw [exp_neg,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log pos]
  field_simp
  exact le_trans (by norm_num : (100:ℝ) ≤ 4^4) (by gcongr)

omit [PrismAPI] [WAPI] in
lemma slack_bound {D L : ℝ} (hD : 4 ≤ D) (le : L ≤ D) :
    (1+(1/D)^2)*((L+6+6*log D)+1)+(1/D)^2 ≤ L + 100*log D := by
  have pos : 0 < D := by linarith
  have one := log_big hD
  have l : (1/D)^2 * L ≤ 1 := by
    field_simp
    nlinarith
  have e : (1/D)^2 ≤ 1 := by field_simp; nlinarith
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ log D by linarith)]

lemma low_sep (pnt : Basic) (sep : Separate e)
    (vine : Vineyard e x f) (inj : Separates f)
    {B : ℝ} (hB : 0 ≤ B) (width : ∀ j, Width (f j) B) :
    wt K * x.e ≤ Fintype.card J *
      (max 0 (B - ell e) + 100 * log (4 + B + breadth e + ell e)) := by
  set D := 4+B+breadth e+ell e
  set L := max 0 (B - ell e)
  have bn := breadth_nonneg e
  have en := ell_nonneg e
  have hD : 4 ≤ D := by unfold D; linarith
  have pos : 0 < D := by linarith
  have L0 : 0 ≤ L := le_max_left ..
  have LB : L ≤ B := max_le hB (by linarith)
  let p : Pitch := ⟨1/D, by positivity, by gcongr⟩
  have tune (z : ℝ) (h : z ≤ D) : z * p.η ≤ 1 := by
    change z * (1/D) ≤ _
    field_simp
    exact h
  have w : 1 ≤ 6 * log D := by linarith [log_big hD]
  exact (harvest p pnt sep vine inj hB width
    (tune _ (by unfold D; linarith)) (tune _ (by unfold D; linarith))
    w (fee_bound hD) (show 0 ≤ L+6+6*log D by linarith)
    (by gcongr; exact le_max_right ..)).trans
      (mul_le_mul_of_nonneg_left (slack_bound hD (by unfold D; linarith)) (by positivity))

lemma low (pnt : Basic) (sep : Separate e) {f : α → J → 𝓞 K}
    (vine : Vineyard e x (Function.swap f))
    {B : ℝ} (hB : 0 ≤ B) (width : ∀ j, Width (fun a => f a j) B) :
    wt K * x.H f ≤ Fintype.card J *
      (max 0 (B - ell e) + 100 * log (4 + B + breadth e + ell e)) := by
  obtain ⟨y,im⟩ := Grading.image x f
  rw [← im.e]
  refine low_sep pnt sep (image_vine vine im) Subtype.val_injective hB ?_
  rintro j σ ⟨_,a,rfl⟩
  exact width j σ a

end Fieldwork

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
