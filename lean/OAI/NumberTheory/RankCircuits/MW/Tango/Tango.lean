module
public import OAI.NumberTheory.RankCircuits.MW.Tango.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Tango

open scoped OAI.NumberTheory.RankCircuits.Tally
open Finset Axis

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι}
  {X : Type*} [PseudoMetricSpace X]

open Market Panel
open Real (exp)
variable {n : ι}

namespace Market

variable (M : Market ι X) {x y z w : X} {t : ℝ}

private lemma eqDist (h : dist x y = 0) (z : X) :
    dist z x = dist z y := by
  cash [dist_triangle z x y,dist_triangle z y x,dist_comm x y]

include M

lemma between_cat (hb : Between x z y t) (w : X) :
    dist z w ^ 2 ≤
      (1-t)*dist x w ^ 2 + t*dist y w ^ 2 - t*(1-t)*dist x y ^ 2 := by
  rw [dist_comm z w, eqDist (M.on_seg hb) w,dist_comm x w,dist_comm y w]
  exact M.cat x y w t hb.nn hb.le

lemma br_opp (hb : Between x z y (1/2)) (w : X) :
    br z x w + br z y w ≤ 0 := by
  cash [M.between_cat hb w,hb.fst,hb.snd] unfold [br]

lemma br_sub (hb : Between x z y t) (w : X) :
    t * br x y w ≤ br x z w := by
  unfold br
  rw [dist_comm x z,hb.fst]
  cash [M.between_cat hb w]

variable {M} {W : Mark ι}

/-- Upgrade a burst-type support tested on regular points. -/
lemma upgrade {k τ ε err : ℝ} (v : Valid M.R W) (ry : M.Reg y)
    (ht : 0 < t) (hp : 0 < τ) (hb : Between x z y (τ/t))
    (ea : err ≤ ε) (eb : 2*t*err ≤ 1)
    (test : ∀ F h, M.Reg F → M.Price W F h →
      br x z F - err*τ*(1+dist x F ^ 2) ≤ τ*(h-k)) :
    Supports t (k-ε) x y (M.Price W) := by
  intro F h hf
  obtain ⟨F',h',r,p,le⟩ := M.restore v y ry t ht F h hf
  have sub : τ * br x y F' ≤ t * br x z F' := by
    have s := M.br_sub hb F'
    rw [div_mul_eq_mul_div] at s
    cash only [(div_le_iff₀ ht).mp s]
  have tt : br x y F' - t*err*(1+dist x F' ^ 2) ≤ t*(h'-k) := by
    cash only [test F' h' r p,sub,ht,hp]
  cash only [tt,le,ea,eb,ht] unfold [br]

/-- Propagate a bound away from the cusp using a cheap farther center. -/
lemma propagate (v : Valid M.R W) {e k : ℝ} {x' y' : X}
    (hb : Between y w y' (1/2))
    (d : dist x y ^ 2 = dist x' y' ^ 2)
    (dm : dist x y ^ 2 = dist z w ^ 2)
    (mid : Supports t (k-e) z w (M.Price W))
    (far : M.Price W x' (k+e)) :
    Supports t (k-3*e) x y (M.Price W) := by
  intro F h p
  have m := mid _ _ ((M.epi v).convex hb.nn hb.le p far)
  unfold br at m ⊢
  rw [dist_comm w,eqDist (M.on_seg hb) (M.seg _ _ _),dist_comm (M.seg F x' _)
    (M.seg y y' _)] at m
  have j := M.joint y y' F x' _ hb.nn hb.le
  rw [dist_comm y' x'] at j
  cash

end Market

def ray (Y : Panel ι → Cell ι → X) (hn : n ∉ K) (u : ℝ) (v : Axis K) (t : ℝ) : X :=
  Y (stage hn v) (step u n v t)

/-- Wheel geometry and price inputs. The v and c coordinates are
recentered so the desired base point has v=c=0. -/
structure Wheel (M : Market ι X) (Y : Panel ι → Cell ι → X) (B : ℝ) : Prop where
  panel : ∀ p, Patch M p (Y p) B
  hub : ∀ p u, Y p (center u) = Y straight (center u)
  tangent : ∀ (K : Finset ι) (n : ι) (hn : n ∉ K),
    ∃ C : ℝ, ∀ u τ : ℝ, 0 < τ → τ ≤ 1/16 →
      ∀ (v : Axis K) s (w : Axis K) s',
      τ^2 * sign s * sign s' * gram v w - C*τ^3 ≤
        br (Y straight (center u)) (ray Y hn u v (sign s * τ)) (ray Y hn u w (sign s' * τ))
  energy : ∀ n u t, 0 < t →
    Supports t 1 (Y straight (center u)) (Y straight (flow u {n} t))
      (M.Energy (.single n))

namespace Wheel

variable {M : Market ι X} {Y : Panel ι → Cell ι → X} {B : ℝ}
  (W : Wheel M Y B) {u C δ τ t ε : ℝ}

private lemma sign_abs (s : Bool) : |sign s| = 1 := by
  cases s <;> rw [sign] <;> cash

private def fee (ι : Type) [Fintype ι] (B u : ℝ) : ℝ :=
  B * Fintype.card ι * exp 4 * exp u


include W

/-- Raising a tangent claim one step (localized cusp version). -/
private lemma localize
    (hn : n ∉ K)
    (S : Burst.Setup n (Y straight (center u))
      (fun v s => ray Y hn u v (sign s * τ)) δ C τ)
    (ih : Supports τ K.card (Y straight (center u)) (Y straight (flow u K τ))
      (M.Price (standard K)))
    (hδ : δ ∈ M.R) (ht : 0 < t) (ht' : τ ≤ t)
    (small : τ * (K.card + 5) ≤ 1)
    (cusp : fee ι B u ≤ τ^2)
    (size : (K.card+5:ℝ)^3 + 1 ≤ C)
    (ea : C^4 * δ ≤ ε) (eb : 2*t*(C^4*δ) ≤ 1) :
    Supports t ((insert n K).card-ε) (Y straight (center u))
      (Y straight (flow u (insert n K) t)) (M.Price (standard (insert n K))) := by
  refine Market.upgrade (τ := τ) (z := Y straight (flow u (insert n K) τ))
    (valid_standard _ _) ((W.panel straight).reg _) ht S.ht ?_ ea eb ?_
  · refine (W.panel straight).between
      (by cash only [ht,S.ht]) (by cash only [ht,ht']) ?_ ?_ (fun i => ?_) <;>
      simp only [flow, center]
    · cash only
    · cash only [ht,τ*((insert n K).card : ℝ)]
    · rw [Pi.zero_apply]
      cash only [ht,τ*pick (insert n K) i]
  intro F h r price
  have test : Bid M.R M.Reg M.Price (standard K) (.single n) (unit n) F h :=
    ⟨Admits.unit n,r, by rwa [← probe, probe_insert hn]⟩
  have tmp : Y straight (flow u (insert n K) τ) =
      ray Y hn u g (sign true * τ) := by
    rw [ray,sign,stage,one_mul,step_g _ _ hn]
  rw [tmp,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
  refine Burst.burst S (M.bg (valid_standard M.R K) (.single n) _)
    ?_ ?_ M.R hδ ?_ ?_ test
  · rwa [ray,stage,sign,one_mul,step_a]
  · rw [ray,stage,sign,one_mul,step_b]
    exact W.energy _ _ _ S.ht
  · intro z hz mz v s
    have P := W.panel (stage hn v)
    refine ⟨Admits.of_in hz, P.reg _, P.bid (W := probe K n z)
      (row_valid (in_probe _ hn hz) _) _ _ ?_⟩
    have abs : |sign s * τ| = τ := by rw [abs_mul,sign_abs,one_mul,abs_of_pos S.ht]
    have sq : (sign s * τ)^2 = τ^2 := by rw [← sq_abs,abs]
    have rent := rent_step u (sign s * τ) n v P.nn (by cash only [abs,S.ht,small])
    have fare := tariff_step hn v (t := sign s*τ) (by rwa [abs]) u mz
    rw [sq] at fare
    cash only [rent,fare,cusp,size] unfold [fee]
  · intro z hz _
    have P := W.panel straight
    refine ⟨Admits.of_in hz, P.reg _, P.bid (W := probe K n z)
      (row_valid (in_probe _ hn hz) _) _ _ ?_⟩
    rw [tariff_center,load_probe _ hn]
    cash only [rent_center (ι := ι) u P.nn,cusp,S.hC] unfold [fee]


private lemma cusp_bound (hn : n ∉ K)
    (ih : ∀ u τ : ℝ, 0 < τ →
      Supports τ K.card (Y straight (center u)) (Y straight (flow u K τ))
        (M.Price (standard K)))
    (ht : 0 < t) (he : 0 < ε) :
    ∃ cost : ℝ, 0 < cost ∧ ∀ u : ℝ, fee ι B u ≤ cost →
      Supports t ((insert n K).card-ε) (Y straight (center u))
        (Y straight (flow u (insert n K) t)) (M.Price (standard (insert n K))) := by
  obtain ⟨c₀,tan⟩ := W.tangent K n hn
  obtain ⟨C,size₁,size₂,size₃⟩ :
      ∃ C : ℝ, c₀ ≤ C ∧ 64 + 16*K.card ≤ C ∧ (K.card+5:ℝ)^3+1 ≤ C := by
    obtain ⟨C,h⟩ := exists_gt (max c₀ (max (64+16*(K.card:ℝ)) ((K.card+5:ℝ)^3+1)))
    have ⟨h1,h2⟩ := max_le_iff.mp h.le
    exact ⟨_, h1, max_le_iff.mp h2⟩
  obtain ⟨δ,mδ,hδ,hδ',ea,eb⟩ : ∃ δ ∈ M.R, 0 < δ ∧ δ ≤ 1/4 ∧
      C^4*δ ≤ ε ∧ 2*t*(C^4*δ) ≤ 1 := by
    have hc4 : 0 < C^4 := by cash only [size₂]
    have ht4 : 0 < 2*t*C^4 := by cash only [hc4,ht]
    obtain ⟨m,hm,mi,hmi⟩ := M.fine (min (1/4) (min (ε/C^4) (1/(2*t*C^4))))
      (lt_min (by cash only) (lt_min (div_pos he hc4) (div_pos (by cash only) ht4)))
    obtain ⟨h1,h2⟩ := le_min_iff.mp hmi.le
    obtain ⟨h2,h3⟩ := le_min_iff.mp h2
    exact ⟨_, mi, inv_pos.mpr hm, h1, by cash only [(le_div_iff₀ hc4).mp h2],
      by cash only [(le_div_iff₀ ht4).mp h3]⟩
  obtain ⟨τ,hτ,small₁,small₂,small₃,small₄⟩ :
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ δ^4 ∧ τ ≤ 1/16 ∧ τ ≤ t ∧ τ*(K.card+5) ≤ 1 := by
    obtain ⟨τ,hτ,s⟩ := exists_between (by cash only [hδ,ht] :
      0 < min (min (δ^4) (1/16)) (min t (1/(K.card+5))))
    simp only [lt_min_iff] at s
    exact ⟨_,hτ,s.1.1.le,s.1.2.le,s.2.1.le,(le_div_iff₀ (by cash only)).mp s.2.2.le⟩
  refine ⟨τ^2, by cash only [hτ], fun u hu =>
    localize W hn ?_ (ih u τ hτ) mδ ht small₃ small₄ hu size₃ ea eb⟩
  refine ⟨hn,hδ,hδ',hτ,small₁,size₂,?_,?_,?_⟩
  · intro v s
    rw [ray, ← W.hub (stage hn v)]
    have d := (W.panel (stage hn v)).iso (center u) (step u n v (sign s*τ))
    rw [speed_step hn, mul_pow, ← sq_abs (sign s), sign_abs] at d
    cash only [d,size₂,gram_bound v,hτ,C^2-gram v v]
  · intro x v
    rw [← W.hub (stage hn v)]
    exact M.br_opp ((W.panel (stage hn v)).between
      (x := step u n v (sign true*τ)) (z := center u) (y := step u n v (sign false*τ))
      (t := 1/2) (by cash only) (by cash only)
      (by simp only [step,center]; cash only)
      (by simp only [step,center,sign]; cash only)
      (fun i => by simp only [step,center,sign,Pi.zero_apply]; cash only)) x
  · intro v s w s'
    cash only [size₁,hτ,tan u τ hτ small₂ v s w s']

/-- **Tango**. Standard full marks on an arbitrary subset of columns
admit the exact marked price support at the center of the wheel. -/
theorem tango (K : Finset ι) (u t : ℝ) (ht : 0 < t) :
    Supports t K.card (Y straight (center u))
      (Y straight (flow u K t)) (M.Price (standard K)) := by
  have P := W.panel straight
  induction K using Finset.induction_on generalizing u t with
  | empty =>
    intro x h p
    rw [flow_empty,br_self,card_empty,Nat.cast_zero]
    cash only [ht,(M.epi (valid_standard _ _)).nn p]
  | @insert n K hn ih =>
    intro x h p
    suffices all : ∀ ε : ℝ, 0 < ε →
        br (Y straight (center u)) (Y straight (flow u (insert n K) t)) x -
          dist (Y straight (center u)) x ^ 2 / 2 ≤
        t * (h - (insert n K).card) + ε by exact le_of_forall_pos_le_add all
    intro e he
    obtain ⟨ε,hε,slack⟩ := exists_between (div_pos he (by cash only [ht] : 0 < 3*t))
    obtain ⟨cost,pos,f⟩ := cusp_bound W hn ih ht hε
    obtain ⟨T,hT,feeLow⟩ := decay (lt_min pos hε) (B * Fintype.card ι * exp 4)
    have low (s : ℝ) (hs : s ≤ -T) : fee ι B s ≤ min cost ε := by
      simpa only [fee,neg_neg] using feeLow (-s) (by cash only [hs])
    let v := min (-T) u
    let w := 2*v-u
    have mid := f v ((low v (min_le_left _ _)).trans (min_le_left _ _))
    have fw := (low w (by cash only)).trans (min_le_right _ _)
    have far : M.Price (standard (insert n K)) (Y straight (center w))
        ((insert n K).card + ε) := by
      apply P.bid (row_valid (in_standard _) _)
      rw [tariff_standard]
      cash only [fw,rent_center (ι := ι) w P.nn] unfold [fee]
    have speed s : dist (Y straight (center u))
        (Y straight (flow u (insert n K) t)) ^ 2 =
        dist (Y straight (center s))
        (Y straight (flow s (insert n K) t)) ^ 2 := by
      rw [P.iso,P.iso,speed_flow,speed_flow]
    have btw : Between (Y straight (flow u (insert n K) t))
        (Y straight (flow v (insert n K) t)) (Y straight (flow w (insert n K) t)) (1/2) := by
      refine P.between (by cash only) (by cash only) ?_ ?_ (fun i => ?_) <;>
        simp only [flow] <;> cash only
    have prop := Market.propagate (valid_standard _ _) btw (speed w) (speed v)
      mid far _ _ p
    cash -zeta only [prop,(lt_div_iff₀ (by cash only [ht] : 0 < 3*t)).mp slack]

end Wheel
end OAI.NumberTheory.RankCircuits.MW.Tango
