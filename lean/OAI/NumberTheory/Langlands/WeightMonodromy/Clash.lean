module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Brake

/-!
# Collision loss

Across disjoint marks of the coefficient alphabet, overlaps are controlled by
contact times letter count times the first moment. This is a rank bound on each
literal echo intersection. No diameter error or asymptotic here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open MeasureTheory

namespace Mesh

variable {G : Type} (p : ℕ)

/-- Folded first moment integrand. -/
def heat (v : Tags G) (s : ℝ) := pair v (fun a => Real.exp (rise p s a.1))

variable [Fact p.Prime] [Finite G]

lemma heat_area (x : StepProfile G) (N : ℝ) :
    IntegrableOn (fun s => heat p (sketch p x N s) s) (shell p) ∧
    (∫ s in shell p, heat p (sketch p x N s) s) = (snapped x N).cost := by
  classical
  let := Fintype.ofFinite G
  let y := snapped x N
  let f g s := y s g * Real.exp s
  let lane i := {s | rise p s (-i) ∈ shell p}
  let V := Finset.Icc (level p y.support.left) (level p y.support.right)
  have eq (s) (hs : s ∈ shell p) :
      heat p (sketch p x N s) s = ∑ g, ∑ i ∈ V, f g (rise p s i) := by
    rw [heat,pair_sketch _ _ hs, tsum_eq_sum (s := V ×ˢ Finset.univ),
      Finset.sum_product_right]
    · rfl
    · rintro ⟨i,g⟩ h
      apply mul_eq_zero_of_left
      by_contra e
      exact h (Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp (support_weight y hs e)).1,Finset.mem_univ _⟩)
  have fi g : Integrable (f g) := y.integrable_exp g
  have fi' g i : IntegrableOn (fun s => f g (rise p s i)) (shell p) :=
    ((measurePreserving_add_right volume _).integrable_comp_of_integrable (fi g)).integrableOn
  have m i : MeasurableSet (lane i) := (ms_shell p).preimage (measurable_id'.add_const _)
  have shift g i :
      (∫ s in shell p, f g (rise p s i)) = ∫ s, (lane i).indicator (f g) s := by
    rw [← integral_indicator (ms_shell p),
      ← integral_add_right_eq_self ((lane i).indicator (f g)) (i * L p)]
    apply integral_congr_ae (.of_forall _)
    intro s
    simp [Set.indicator,lane,rise]
  have last g s : ∑ i ∈ V, (lane i).indicator (f g) s = f g s := by
    rw [Finset.sum_eq_single (level p s)]
    · exact Set.indicator_of_mem (show s ∈ lane _ from level_eq.mp rfl) _
    · intro i _ hi
      exact Set.indicator_of_notMem (show s ∉ lane i from mt level_eq.mpr (Ne.symm hi)) _
    · intro h
      rw [Set.indicator_of_mem (show s ∈ lane _ from level_eq.mp rfl) (f g)]
      suffices y s g = 0 by simp [f,this]
      by_contra e
      obtain ⟨l,r⟩ := y.support.le_hull (show (s,g) ∈ y.support from e)
      exact h (Finset.mem_Icc.mpr ⟨level_mono p l,level_mono p r.le⟩)
  have fg g : IntegrableOn (fun s => ∑ i ∈ V, f g (rise p s i)) (shell p) :=
    integrable_finsetSum _ fun i _ => fi' g i
  constructor
  · exact (integrable_finsetSum _ fun g _ => fg g).congr
      ((ae_restrict_mem (ms_shell p)).mono fun s hs => (eq s hs).symm)
  rw [setIntegral_congr_fun (ms_shell p) (show Set.EqOn _ _ _ from eq),
    integral_finsetSum _ (fun g _ => fg g), StepProfile.cost_eq_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_finsetSum _ (fun i _ => fi' g i)]
  simp only [shift]
  rw [← integral_finsetSum _ (fun i _ => (fi g).indicator (m i))]
  exact integral_congr_ae (.of_forall (last g))

end Mesh


namespace Jets.Site

open Mesh Thick AinfOrder

variable {q : Nat.Primes} [Fact q.val.Prime] {K : GField} (w : Site K q)

/-- Disjoint sticks with common upper bound on contact.
Expense per first mark is measured per unfolded radius, so the resulting
collision estimate uses the ordinary first exponential moment. -/
structure SplitCost (x y : StepProfile K.G) (d c b : ℝ) : Prop where
  nn : 0 ≤ c
  nn' : 0 ≤ b
  bound : ∀ s ∈ shell q, ∀ r, w.load y d s r ≤ b
  cross : ∀ s ∈ shell q, ∀ a, weight q x s a ≠ 0 →
    ∀ z, w.Uses y d s (w.seat a) z →
      some a ≠ z ∧ w.touch (some a) z ≤ c * q.val ^ a.1

variable [BoxBranchAPI]

lemma match_trunk (a : Tag K.G) (v : Multiset (Stick K.G)) (c : ℝ)
    (h : ∀ z ∈ v, w.On (w.seat a) z ∧ some a ≠ z ∧ w.touch (some a) z ≤ c) :
    ∃ d, BoxMatch q (letter w.emb a) (w.trunk (w.seat a) v) d ∧
      d * L q ≤ c * v.card := by
  induction v using Multiset.induction_on with
  | empty =>
    rw [trunk,Multiset.map_zero,Multiset.prod_zero]
    exact ⟨0,.one _ _,by simp⟩
  | cons z v ih =>
    obtain ⟨m,vm,p⟩ := ih (fun _ hy => h _ (Multiset.mem_cons_of_mem hy))
    obtain ⟨hz,ne,hc⟩ := h z (Multiset.mem_cons_self ..)
    obtain ⟨d,dm,e⟩ := w.stick_touch (a := some a) rfl hz ne
    rw [trunk,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
    refine ⟨_,dm.mul vm,?_⟩
    push_cast
    linarith

lemma Tail.match_at {w : Site K q} {a : Tag K.G} {x y : AinfOrder q K} (t : w.Tail (w.seat a) x y)
    {d} (h : BoxMatch q (letter w.emb a) x d) : BoxMatch q (letter w.emb a) y d := by
  obtain ⟨z,rfl,hz⟩ := t
  have hn : z ∉ w.tableOf a := by
    rw [(w.table_eq _ _).mpr rfl]
    intro l
    exact (ne_of_lt l) hz
  have b := BoxBranchAPI.branch (twistEmb w.emb a.2) (-a.1)
  rw [letter, b.match_iff] at h ⊢
  rw [map_mul,norm_mul,le_antisymm (b.eval_le z) (le_of_not_gt hn),mul_one,h]

lemma match_coeff {x y d c b} (hc : w.SplitCost x y d c b) (hd : 0 ≤ d)
    (j : ℕ) {s} (hs : s ∈ shell q) (a : Tag K.G) (ha : weight q x s a ≠ 0) :
    ∃ r, BoxMatch q (letter w.emb a) (w.coeff y d j s) r ∧
      r * L q ≤ c*b*N j * q.val ^ a.1 := by
  obtain ⟨r,m,p⟩ := w.match_trunk a (w.actual y d j s (w.seat a)) _
    (fun z hz => ⟨w.bundle_on _ _ _ z hz,
      hc.cross s hs a ha z (w.use_actual y d j hs _ z hz)⟩)
  refine ⟨r, (w.tail _ _ _).match_at m,p.trans ?_⟩
  have le := (w.actual_upper y d hd j hs (w.seat a)).trans
    (mul_le_mul_of_nonneg_right (hc.bound s hs _) (N_pos j).le)
  exact (mul_le_mul_of_nonneg_left le (mul_nonneg hc.nn
    (zpow_pos (pos q) _).le)).trans (le_of_eq (by ring))

end Jets.Site

namespace Mesh

variable {G : Type} {q : ℕ} {I : Set ℝ}

/-- Heat per mark. -/
def ray (q) (a : Tag G) (s : ℝ) := Real.exp (rise q s a.1)

lemma ray_integrable (i : Piece q I) (a : Tag G) : IntegrableOn (ray q a) I :=
  ((Real.continuous_exp.comp (continuous_id'.add continuous_const)).integrableOn_Icc).mono_set
    (i.sub.trans Set.Ico_subset_Icc_self)

lemma heat_cons (a : Tag G) (v : Tags G) :
    heat q (a ::ₘ v) = ray q a + heat q v := by
  ext; simp [heat,pair,ray]

lemma heat_zero : heat q (0 : Tags G) = 0 := by ext; simp [heat,pair]

lemma heat_integrable (i : Piece q I) (v : Tags G) : IntegrableOn (heat q v) I := by
  induction v using Multiset.induction_on with
  | empty => rw [heat_zero]; exact integrable_zero _ _ _
  | cons a v ih => rw [heat_cons]; exact (ray_integrable i a).add ih

end Mesh

namespace Reed

open Mesh Thick _root_.NumberField MT Analysis.Langlands.Square Slots Vox Jets
open scoped Echo.Console

variable {q : Nat.Primes} [Fact q.val.Prime] {K : GField} {B : Bank} {O : Optic B q .base}
    (R : Reed O) [Echo.Console B] {I : Set ℝ}

lemma clash_mul {x y z : AinfOrder q K} (h : Playable (x*y)) (hz : Playable z)
    (i : Piece (q:ℕ) I) (t) :
    let c l := (R.noteAt K l Set.univ t I ⊓ R.noteAt K z Set.univ t I).len
    c (x*y) ≤ c x + c y :=
  have f := i.strip .univ t
  (R.well K f).collision_mul (R.clef f h) (R.wet f hz) (R.slot_stable f hz)

lemma clash_length {x z : AinfOrder q K} (hx : R.Degree x 1) (hz : Playable z)
    {r} (m : BoxMatch q x z r) {f} (hf : Strip q f) :
    (R.listenAt K x f ⊓ R.listenAt K z f).len =
      ∫ p, f p - MT.spend .base q r f p ∂rays := by
  have g := hf.spend .base (by exact_mod_cast m.nonneg : 0 ≤ (r:ℝ))
  rw [integral_sub hf.toFrame.integrable g.toFrame.integrable,inf_comm]
  refine ((R.well K hf).overlap (R.clef hf hz) (R.wet hf hx.play)).trans ?_
  rw [R.slot_match hf hx.play m]
  change (R.listenAt K x f).len - (R.listenAt K x (MT.spend .base q r f)).len = _
  rw [hx.len hf,hx.len g,one_mul,one_mul]

variable [BoxBranchAPI] [O.OK] (w : Site K q)

lemma clash_letter {z : AinfOrder q K} (hz : Playable z) {a : Tag K.G} {r}
    (m : BoxMatch q (letter w.emb a) z r)
    (i : Piece (q:ℕ) I) (t) {c : ℝ} (h : r * L q ≤ c * q.val ^ a.1) :
    (R.noteAt K (letter w.emb a) Set.univ t I ⊓ R.noteAt K z Set.univ t I).len ≤
      c * ∫ s in I, Mesh.ray q a s := by
  have hf := i.strip .univ t
  have g := hf.spend .base (by exact_mod_cast m.nonneg : 0 ≤ (r:ℝ))
  rw [noteAt,noteAt,R.clash_length (R.degree_letter w.emb a) hz m hf]
  refine le_trans (b := ∫ p, c * I.indicator (Mesh.ray q a) p.2 ∂rays) ?_ ?_
  · apply integral_mono (hf.toFrame.integrable.sub g.toFrame.integrable)
      ((measurePreserving_snd.integrable_comp_of_integrable
        ((integrable_indicator_iff i.ms).mpr (ray_integrable i a))).const_mul c)
    intro p
    simp only [Pi.sub_apply,Function.comp_apply]
    by_cases hp : p.2 ∈ I
    · rw [Set.indicator_of_mem hp,Mesh.ray,exp_rise,MT.spend,fade,radius,Real.exp_neg,div_inv_eq_mul]
      refine sub_le_comm.mp (le_max_of_le_left (sub_le_sub_left ?_ _))
      rw [mul_comm (Real.exp p.2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hp,mul_zero,sub_nonpos]
      exact (Set.indicator_of_notMem (show p ∉ Set.univ ×ˢ I from fun k => hp k.2)
        (fun _ => max t 0)).trans_le (fade_nonneg ..)
  · rw [integral_const_mul,rays,integral_fun_snd,integral_indicator i.ms]
    simp

lemma clash_many {z : AinfOrder q K} (hz : Playable z)
    (i : Piece (q:ℕ) I) (t) {c : ℝ} (v : Tags K.G)
    (h : ∀ a ∈ v, ∃ r, BoxMatch q (letter w.emb a) z r ∧ r * L q ≤ c * q.val ^ a.1) :
    (R.noteAt K (word w.emb v 0) Set.univ t I ⊓ R.noteAt K z Set.univ t I).len ≤
      c * ∫ s in I, heat q v s := by
  induction v using Multiset.induction_on with
  | empty =>
    rw [word,Multiset.map_zero,Multiset.prod_zero,pow_zero,mul_one,
      noteAt,listenAt, R.slot_one K (i.strip .univ t), run_bot,bot_inf_eq,Echo.len_bot,heat_zero]
    simp
  | cons a v ih =>
    have e : word w.emb (a ::ₘ v) 0 = letter w.emb a * word w.emb v 0 := by simp [word]
    obtain ⟨r,m,p⟩ := h a (Multiset.mem_cons_self ..)
    rw [e,heat_cons,integral_add' (ray_integrable i a) (heat_integrable i v),mul_add]
    exact (R.clash_mul (e ▸ play_word _ _ _) hz i t).trans
      (add_le_add (R.clash_letter w hz m i t p) (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))))

section
omit [BoxBranchAPI] [O.OK]

lemma Fabric.clash_union {R : Reed O} {s : Cut} {t} {μ ν : Set ℝ → Echo B.geo (𝓞 K)}
    (f : R.Fabric s t μ) (g : R.Fabric s t ν) {J}
    (i : Piece (q:ℕ) I) (j : Piece (q:ℕ) J) (d : Disjoint I J) :
    (μ (I ∪ J) ⊓ ν (I ∪ J)).len = (μ I ⊓ ν I).len + (μ J ⊓ ν J).len := by
  have val (S) : (μ S ⊓ ν S).len = (μ S).len + (ν S).len - (μ S ⊔ ν S).len := by
    linarith [Echo.valuation (μ S) (ν S)]
  rw [val,val,val,f.len_union i j d,g.len_union i j d]
  linarith [(f.sup g).len_union i j d]

end

/-- Pair collision bound for local masters. -/
lemma clash {x y d c b} (hc : w.SplitCost x y d c b) (hd : 0 ≤ d) (j : ℕ) (t : ℝ) :
    (R.sheet w j x 0 t ⊓ R.sheet w j y d t).len ≤ c*b*x.cost*N j^2 := by
  obtain ⟨hf,ha⟩ := heat_area q x (N j)
  have hc₀ : 0 ≤ c*b*N j := mul_nonneg (mul_nonneg hc.nn hc.nn') (N_pos j).le
  have hc' : (snapped x (N j)).cost ≤ N j * x.cost := by
    refine (StepProfile.cost_mono (snapped_le x (N_pos j).le)).trans ?_
    rw [StepProfile.cost_scale,max_eq_left (N_pos j).le]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc' hc₀).trans (le_of_eq (by ring)))
  unfold sheet
  rw [← ha,show tileDepth q 0 j = 0 by simp [tileDepth]]
  have f := R.fabric w.emb (sketch q x (N j)) 0 .univ (t*N j)
  have g := R.fabric w.emb (sketch q y (N j)) (tileDepth q d j) .univ (t*N j)
  refine divide ((sketch q x (N j)).pair (sketch q y (N j))) (all q) ?_ ?_ ?_
  · simp [f.empty,Echo.len_bot]
  · intro S i sub s hs flat
    have e : Set.EqOn (fun u => heat q (sketch q x (N j) u) u)
        (heat q (sketch q x (N j) s)) S := by
      intro u hu; dsimp only; rw [flat.left hu hs]
    rw [R.mosaic_flat _ _ _ hs flat.left, R.mosaic_flat _ _ _ hs flat.right,
      setIntegral_congr_fun i.ms e]
    exact R.clash_many w (play_word _ _ _) i _ _ fun a ma =>
      w.match_coeff hc hd j (sub hs) a (weight_ne x (sub hs) ma)
  · intro _ _ i k d ih ih'
    rw [f.clash_union g i k d, setIntegral_union d k.ms (hf.mono_set i.sub) (hf.mono_set k.sub),
      mul_add]
    exact add_le_add ih ih'

end Reed
end OAI.NumberTheory.Langlands.WeightMonodromy
