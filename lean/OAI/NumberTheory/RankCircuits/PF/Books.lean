module

public import OAI.NumberTheory.RankCircuits.PF.Listings

/-!
# Value of a listing after the reservoir game
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open scoped Classical

lemma height_line {D V : Type} {P : Market V D} (a : Air K) (k : Temp P) (x y) :
    a.height k (line K x y) = 0 := by
  rw [line,map_smul,Air.height_pack]
  have e : (⨆ i, (a.session k).v ((a.σ ∘ wire Bool K) i)) = 1 := by
    apply le_antisymm
    · refine ciSup_le (fun i => ?_)
      simp only [Function.comp_apply,wire]
      split <;> simp
    · apply le_trans _ (le_ciSup (Set.finite_range _).bddAbove (true,true))
      simp [wire]
  rw [Session.ht,e,Real.log_one,smul_zero]

lemma wire_height (C : Chart S) (a : Air K) (k : Temp C.P) (μ : Toss C.Move) (r) :
    a.height k ((C.reservoir K r).stock μ) = 0 := by
  simp only [Chart.reservoir,Game.stock,Toss.linear]
  refine Eq.trans (μ.avg_congr ?_) (μ.const _)
  intro m _
  cases m <;> simp [Chart.wires,Chart.base,Chart.lineV,height_line]

lemma wire_bound (K : Type) [Field K] (C : Chart S) :
    ∃ B, 0 ≤ B ∧ ∀ r μ, bulk ((C.reservoir K r).stock μ) ≤ B := by
  obtain ⟨b,h⟩ := (Set.finite_range (fun m => bulk (C.wires K m))).bddAbove
  refine ⟨|b|,abs_nonneg _,fun r μ => ?_⟩
  rw [Game.stock,Toss.linear]
  exact μ.le (fun i => (h (Set.mem_range_self i)).trans (le_abs_self _))


variable [NumberField K]

inductive Valid : Air K → ℝ → Prop
  | base : Valid (cold K) 0
  | place (w : Place K) {c} (hc : 0 < c) : Valid (warm w) c

lemma Valid.nn {a : Air K} {c} (h : Valid a c) : 0 ≤ c := by cases h; rfl; positivity
lemma Valid.mode {a : Air K} {c} (h : Valid a c) : Mode a.σ a.v a.na c := by
  cases h with
  | base => exact Mode.cold (arch0 K)
  | place w hc =>
    cases w with
    | arch σ => exact Mode.arch σ _ hc
    | fin e => exact Mode.fin e.2 _ hc

variable (C : Chart S)

lemma solo_compare {a : Air K} {c} (hv : Valid a c) :
    ∃ D, ∀ᶠ n in atTop, ∀ μ,
      |(C.reservoir K (η n)).solo a (phase C c n) μ -
        (C.reservoir K (η n)).solo (cold K) C.P.frozen μ| ≤ D / date n := by
  cases hv with
  | base => exact ⟨0, .of_forall fun _ _ => by simp [phase_zero]⟩
  | @place w c hc =>
    obtain ⟨s,hs⟩ : ∃ s, w ∈ spots s := by
      cases w with
      | arch => exact ⟨∅,by simp⟩
      | fin e => exact ⟨{e},by simp⟩
    obtain ⟨B,hB,bd⟩ := wire_bound K C
    let d := c * C.P.tax * B
    have dn : 0 ≤ d := by cash [C.P.tax_pos]
    refine ⟨((spots s).card + 1) * d, ?_⟩

    filter_upwards [phase_eventually C hc.le] with n hn μ
    let x := (C.reservoir K (η n)).stock μ
    have hx := (C.reservoir K (η n)).stock_nn μ
    have err (v) :
        0 ≤ ((cold K).Q C.P.frozen x + d / date n) - (warm v).Q (phase C c n) x := by
      have := (warm v).Q_upper (phase C c n) hx
      rw [wire_height,hn] at this
      cash [bd (η n) μ, C.P.tax_pos,c/(date n)*C.P.tax]
    have one := Finset.single_le_sum (fun v _ => err v) hs
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const (b := d / date n), nsmul_eq_mul] at one
    simp only [Game.solo,add_sub_add_right_eq_sub]
    change |(warm w).Q _ x - (cold K).Q _ x| ≤ _
    cash -zeta [err w,Air.Q_product _ (phase_pos C hc n) s (show 0 ≤ x from hx)]

def baseline (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (C.reservoir K (η n)).pot (Game.zero C.Site K) (cold K) C.P.frozen

def book (a : Air K) (c : ℝ) (l : Listing S K) (n : ℕ) : ℝ :=
  κ n * ((C.reservoir K (η n)).pot (l.game C n) a (phase C c n) -
    baseline C K n)


lemma κ_small (D : ℝ) : Tendsto (fun n => κ n * (D / date n)) atTop (𝓝 0) := by
  have e n : κ n * (D / date n) = D / N n ^ 2 := by
    have h := Npos n
    rw [κ,date_eq]; field_simp
  simp_rw [e]
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp large_N)

lemma book_empty {a : Air K} {c} (hv : Valid a c) :
    Tendsto (book C a c Listing.empty) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := solo_compare C hv
  apply squeeze_zero_norm' (a := fun n => κ n * (D / date n)) _ (κ_small D)
  filter_upwards [hD] with n hn
  let G := C.reservoir K (η n)
  let H := (Listing.empty (K := K)).game C n
  let k := phase C c n
  have e (μ ν) : G.winnings H a k μ ν = G.solo a k μ := by
    have h1 : H.lot = fun _ => 0 := by
      funext i
      simp [H,Listing.game,Listing.empty]
    have h2 : H.score = fun _ => 0 := by
      funext i
      simp [H,Listing.game,Listing.empty]
    simp [Game.winnings,Game.solo,Game.stock,h1,h2,Toss.const]
  rw [book, Real.norm_eq_abs,abs_mul, abs_of_pos (κpos n)]
  apply mul_le_mul_of_nonneg_left _ (κpos n).le
  obtain ⟨μ,ν,he⟩ := G.pot_attained H a k
  obtain ⟨v,hv⟩ := G.solo_attained (cold K) C.P.frozen

  cash [hn v,hn μ,e μ ν,e v ν,G.solo_le (cold K) C.P.frozen μ,G.le_pot H a k v ν]
    unfold [baseline]

lemma book_product (l : Listing S K) {c} (hc : 0 < c) (n : ℕ) (s : Finset (FinPlace K)) :
    ∑ _ ∈ spots s, book C (cold K) 0 l n ≤ ∑ w ∈ spots s, book C (warm w) c l n := by
  simp only [book,phase_zero,← Finset.mul_sum,Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (κpos n).le
  exact sub_le_sub (Game.pot_product _ _ _ (phase_pos C hc n) s) (le_refl _)

lemma book_upper (l : Listing S K) {c} (hc : 0 < c) (w : Place K) {δ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, book C (warm w) c l n ≤
      book C (cold K) 0 (l.pay (compRate w c)) n + δ := by
  obtain ⟨B,_,hB⟩ := wire_bound K C
  obtain ⟨b,bn,hb⟩ := l.small C
  let D := c * C.P.tax * (B+b)
  filter_upwards [l.compensate C w hc.le, phase_eventually C hc.le, hb,
    (κ_small D).eventually (ge_mem_nhds hδ)] with n cost temp bd small
  let G := C.reservoir K (η n)
  let H := l.game C n
  let H' : Game _ _ l.Acts := (l.pay (compRate w c)).game C n
  let k := phase C c n
  obtain ⟨μ,ν,eq⟩ := G.pot_attained H (warm w) k
  have le := G.le_pot H' (cold K) C.P.frozen μ ν

  rw [Game.winnings,show H'.stock = H.stock from rfl] at le
  have charge :
      k.val * (warm w).height k (H.stock ν) + ν.avg H.score ≤ ν.avg H'.score := by
    rw [Game.stock,Toss.linear, ← Toss.mul, ← Toss.add]
    exact ν.mono cost
  have size : bulk (G.stock μ + H.stock ν) ≤ B+b := by
    rw [map_add]
    apply add_le_add (hB _ _)
    rw [Game.stock,Toss.linear]
    apply le_trans (ν.le bd)
    have : N n ≤ κ n := le_self_pow₀ (by cash unfold [N]) (by decide)
    exact mul_le_of_le_one_right bn (by cash)
  have up := (warm w).Q_upper k (add_nonneg (G.stock_nn μ) (H.stock_nn ν))
  have zero : (warm w).height k (G.stock μ) = 0 := wire_height ..
  rw [map_add,zero,zero_add,mul_add,← mul_assoc _ C.P.tax] at up
  have error : k.val * C.P.tax * bulk (G.stock μ + H.stock ν) ≤ D / date n := by
    unfold D
    cash -zeta only [show k.val = _ from temp,size,hc,date_pos n,
      k.val * C.P.tax, mul_le_mul_of_nonneg_left size
        (mul_nonneg k.property.1 C.P.tax_pos.le)]

  have bound : G.pot H (warm w) k ≤ G.pot H' (cold K) C.P.frozen + D / date n := by
    cash -zeta only [eq,le,charge,error,up] unfold [Game.winnings]
  rw [book,book,phase_zero]
  change κ n * (G.pot H (warm w) k - _) ≤ κ n * (G.pot H' (cold K) C.P.frozen - _) + _
  cash -zeta only [mul_le_mul_of_nonneg_left bound (κpos n).le,small]


lemma slack (b d : ℝ) :
    ∀ᶠ n in atTop, b * (N n / κ n) + d / date n ≤ η n / 10 := by
  have t : Tendsto (fun n => b / N n + d * η n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b) |>.div_atTop large_N).add (small_η.const_mul d)
  filter_upwards [t.eventually (ge_mem_nhds (by cash : (0:ℝ) < 1/10))] with n hn
  have h := mul_le_mul_of_nonneg_right hn (ηpos n).le
  rw [show 1/10 * η n = η n / 10 by ring] at h
  apply h.trans_eq'
  have hp := Npos n
  rw [date_eq,κ,η]; field_simp

/-- Difference bound by a price witness with good geometry. -/
lemma book_difference {a : Air K} {c} (hv : Valid a c)
    (l l' : Listing S K) :
    ∀ᶠ n in atTop, ∃ p : LocalPrice C a c n, C.Sound p.dist (η n) ∧
      book C a c l n - book C a c l' n ≤
        (∑ i, (l.menu i).play a.σ (a.mark C n p)) -
        (∑ i, (l'.menu i).play a.σ (a.mark C n p)) + η n := by
  obtain ⟨D,hD⟩ := solo_compare C hv
  obtain ⟨b,hb,e⟩ := l.small C
  obtain ⟨b',hb',e'⟩ := l'.small C
  filter_upwards [hD,e,e',slack (C.P.spread * (b+b')) (2*D),
    small_η.eventually (ge_mem_nhds C.pos),phase_eventually C hv.nn] with n bd s s' err small temp

  have diff := Game.difference (C.reservoir K (η n)) (l.game C n) (l'.game C n)
    a (phase C c n) (B := (b+b') * (N n / κ n))
    (fun j => (s j).trans (mul_le_mul_of_nonneg_right (by cash) (by cash)))
    (fun j => (s' j).trans (mul_le_mul_of_nonneg_right (by cash) (by cash)))
    (sub_lt_self _ (by cash : 0 < η n / κ n))
  rw [temp] at diff
  obtain ⟨p,μ,near,maximal,val⟩ := diff
  have stay : μ .stay ≠ 0 := C.interior (K := K) μ (ηpos n) small (fun ν => by
    cash [near ν,bd μ,bd ν])
  refine ⟨p,C.sound a p (ηpos n).le (μ.maximal maximal stay), ?_⟩
  rw [← Listing.play, ← Listing.play]
  cash only [mul_le_mul_of_nonneg_left val (κpos n).le] unfold [book]

omit [NumberField K] in
lemma local_nonempty {a : Air K} {c} (hc : 0 ≤ c) (n) : Nonempty (LocalPrice C a c n) := by
  let k : Temp C.P := ⟨C.P.μ,C.P.μpos.le,le_rfl⟩
  let G := Game.zero C.Site K
  obtain ⟨p,_⟩ := G.winner G a k
  let d := (c / date n) / k.val
  have hk : 0 < k.val := C.P.μpos
  unfold LocalPrice
  rw [← show d * k.val = c / date n from div_mul_cancel₀ _ hk.ne']
  exact ⟨p.scale (div_nonneg (by cash) hk.le)⟩

end OAI.NumberTheory.RankCircuits.PF
