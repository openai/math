module
public import OAI.NumberTheory.ShaFiniteness.Section.Basic
import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# Low-cost eigensections

In degree `m²`, instead of monomials (exponential cost), we use
eigenvectors for translation by the deck group `E[m]`. They are
indexed by the dual group, itself identified with `E[m]`. They
admit a simple sigma formula which gives Galois covariance and
polynomial cost, using familiar torsion separation estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


variable (E : Geo) {m : ℕ}

def eigCover (t : Grid m) (x : Z) := E.T.psi (m • x) t.up / E.T.lead t.up

def eigS (t : Grid m) := lowerS E m 1 (eigCover E t)

lemma eigCover_sec (t : Grid m) : E.T.Sec (m^2*1 : ℕ) 0 (eigCover E t) := by
  have hz : pr 0 = pr (m • t.up) := by simp [t.val_killed]
  push_cast
  refine ((((E.T.sec_psi t.up).pull_nat m).relabel hz).div_const (E.T.lead t.up)).congr
    fun x => ?_
  rw [E.T.psi_swap,phase.nsmul_right,zero_sub,phase.neg_left,phase.nsmul_left,eigCover]
  mon_eq

lemma Sects_eigS (t : Grid m) : eigS E t ∈ Sects E m 1 :=
  Sects_lowerS (eigCover_sec E t)

lemma eigS_pr (t : Grid m) (x) :
    eigS E t (pr x) =
      E.T.psi (m • x) t.up / E.T.lead t.up / E.T.lead (m • x) := by
  rw [eigS,lowerS_pr (eigCover_sec E t),eigCover,pow_one]

lemma eigS_zero (t : Grid m) (P) :
    eigS E t P = 0 ↔ t.val + m • P = 0 := by
  obtain ⟨x,rfl⟩ := pr_surjective P
  simp [eigS_pr,div_eq_zero_iff]

lemma eigS_add (t s : Grid m) (P) :
    eigS E t (s.val + P) = eigS E t P * Grid.chi m t s := by
  obtain ⟨x,rfl⟩ := pr_surjective P
  have hz : pr (m • s.up) = 0 := by simp [s.val_killed]
  rw [← Grid.pr_up,← map_add,eigS_pr,eigS_pr,smul_add,
    E.T.psi_period_left hz,E.T.lead_period hz,Grid.chi_def,pow_mul,phase.nsmul_left]
  mon_eq

private lemma map_psi_lead {g} (m : ℕ) (x z : E.Match g) (hz : E.point (m • z) = 0) :
    g (E.T.psi (E.first (m • x)) (E.first z) / E.T.lead (E.first z) /
      E.T.lead (E.first (m • x))) =
      E.T.psi (E.second (m • x)) (E.second z) / E.T.lead (E.second z) /
        E.T.lead (E.second (m • x)) := by
  have hp : E.polar g z (m • x) =
      g (phase (E.first z) (E.first (m • x))) / phase (E.second z) (E.second (m • x)) := by
    rw [Bichar.nsmul_right, ← Bichar.nsmul_left]
    change E.cross (m • z) x = _
    rw [E.cross_symm,E.cross_period _ hz]
    simp only [map_nsmul,phase.nsmul_left,phase.nsmul_right]
  rw [Theta.psi, Theta.psi, phase_swap (E.first _),phase_swap (E.second _),
    ← map_add,← map_add,map_div₀,map_div₀,map_mul,map_inv₀,E.sigma_ratio,
    E.lead_ratio,E.lead_ratio,E.ratio_add,hp]
  mon_eq

lemma map_eigS (g : AutC) {t s : Grid m} (h : E.auto g t = s.val) (P) :
    g (eigS E t P) = eigS E s (E.auto g P) := by
  let z : E.Match g := ⟨(t.up,s.up),by change E.auto g (pr _) = pr _; simpa⟩
  let x : E.Match g := ⟨(P.up,(E.auto g P).up),by change E.auto g (pr _) = pr _; simp⟩
  have hz : E.point (m • z) = 0 := by
    rw [map_nsmul]
    change m • pr t.up = 0
    simp [t.val_killed]
  have e := map_psi_lead E m x z hz
  rw [map_nsmul,map_nsmul] at e
  simpa only [eigS,lowerS_apply,eigCover,pow_one] using! e

variable (m) [NeZero m]

lemma eigS_independent : LinearIndependent ℂ (eigS E (m := m)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha t
  obtain ⟨X,hX⟩ := exists_ne (-t.val)
  let P := DivisibleBy.div X m
  have hp : eigS E t P ≠ 0 := by
    rw [Ne,eigS_zero,DivisibleBy.div_cancel X (NeZero.ne _),add_comm]
    exact fun h => hX (eq_neg_of_add_eq_zero_left h)
  have e : ∑ z, (a z * eigS E z P) * ∑ s, Grid.chi m z s * Grid.chi m s t = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have h := congrFun ha (s.val + P)
    simp only [Finset.sum_apply,Pi.smul_apply,eigS_add,smul_eq_mul,← mul_assoc] at h
    rw [h]; exact zero_mul _
  simpa [(Grid.perfect m).orthogonal,hp] using e

lemma span_eigS : Submodule.span ℂ (Set.range (eigS E (m := m))) = Sects E m 1 := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨t,rfl⟩
    exact Sects_eigS E t
  · rw [finrank_Sects E m 1 (by have := Nat.pos_of_neZero m; positivity), finrank_span_eq_card (eigS_independent ..),
      Grid.card,mul_one]

variable {E m}

lemma Sects.add_grid {f} (hf : f ∈ Sects E m 1) (s : Grid m) :
    (fun P => f (s.val + P)) ∈ Sects E m 1 := by
  rw [← span_eigS] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t,rfl⟩ := hf
    rw [show (fun P => eigS E t (s.val + P)) = Grid.chi m t s • eigS E t from
      funext fun P => (eigS_add ..).trans (mul_comm ..)]
    exact Submodule.smul_mem _ _ (Sects_eigS ..)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h => exact Submodule.smul_mem _ _ h

variable (E)

lemma feeS_eigS (w) (t : Grid m) (P) :
    feeS E m 1 w (eigS E t) P =
      E.delta w (m • P + t.val) / green E w t.val := by
  obtain ⟨x,rfl⟩ := pr_surjective P
  have ht : IsOfFinAddOrder t.val :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,Nat.pos_of_neZero _,t.val_killed⟩
  rw [feeS,eigS_pr,map_div₀,map_div₀,E.v_psi,v_lead,v_lead,Grid.pr_up,map_nsmul,
    add_comm t.val,E.logN_add_tors w _ ht,E.logN_tors w ht,Real.exp_zero,mul_one,pow_one]
  mist only

lemma green_grid_bound (w) (t : Grid m) :
    w.v m ≤ w.loss (m^2) * E.slack w * green E w t.val := by
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_neZero m
  rcases eq_or_ne t.val 0 with h|h
  · rw [h,green_zero]
    cases w <;> mist only [hm]
  rw [green_of_ne _ _ h]
  cases w with
  | inf g => mist only [hm,E.rho_grid (.inf g) (Nat.pos_of_neZero m) t.property h]
  | fin e =>
    by_contra hn
    mist +canonProp only [hn,h,t.val_killed,E.rho_exact (.fin e) (P := t.val) m (by mist only [hn])]

lemma feeS_eigS_bound (w) (t : Grid m) (P) :
    feeS E m 1 w ((m:ℂ) • eigS E t) P ≤ w.loss (m^2) * E.slack w ^ 2 := by
  rw [feeS_smul,feeS_eigS]
  mist only [green_grid_bound E w t]

end OAI.NumberTheory.ShaFiniteness
