module

public import OAI.NumberTheory.RankCircuits.Prism
public import OAI.NumberTheory.RankCircuits.Spindle.Marker
public import OAI.NumberTheory.RankCircuits.Spindle.Strand
public import OAI.NumberTheory.RankCircuits.Over.Embeddings

/-! # Laying down the strands -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open Surface NumberField WPrism Real

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinEmb K p} {J : ℤ}

def period (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) : ℕ+ :=
  ⟨padF K p,padF_pos⟩

local notation "R" => Surface p (period K p)
local notation "T" => Over K R
local notation "G" => Gal(K/ℚ)
local notation "q" => (p.val : ℝ)

structure Loom (v : FinEmb K p) (J : ℤ) extends Marker v where
  D : ℕ
  large : J ≤ D
  map : R →+* Ainf p
  on_base (a) : map (inB a) = Base.inc a
  teich : W.IsTeich (map u)
  spec : W.ghost D (map u) = v t - W.ghost 0 c

namespace Loom
variable (P : Loom v J)

def μ := (log q / padE K p) * q⁻¹ ^ P.D
def k (j : Shift J) := p.val ^ (P.D - j.val : ℤ).toNat
def e (j) := P.k j * padE K p


lemma μ_pos : 0 < P.μ :=
  mul_pos (div_pos (W.log_pos p) (by exact_mod_cast padE_pos)) (pow_pos (inv_pos.mpr (W.q_pos p)) _)

open Filter Topology

theorem fine (v : FinEmb K p) (J : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Loom v J, P.μ < ε := by
  have h := (W.inv_pow_tendsto p).const_mul (log q / padE K p)
  rw [mul_zero] at h
  obtain ⟨D,hμ,hD⟩ := ((h.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop J.toNat)).exists
  obtain ⟨M⟩ := marker_exists v
  have h0 : ‖v M.t - W.ghost 0 M.c‖ < 1 := by
    rw [norm_sub_rev,M.radius]; exact padRadius_lt
  obtain ⟨s,hs,e⟩ := W.teich_exists _ h0.le
  let t := W.phi (-D) s
  have hD' : W.ghost D t = v M.t - W.ghost 0 M.c := by simp [t,e]
  have ht := hs.phi (-D)
  have ht' : ‖W.ghost 0 t‖ < 1 :=
    (W.norm_ghost_le ..).lt_of_ne (fun h => by
      rw [← W.unit_ghost, W.unit_ghost _ D,hD'] at h
      exact h0.ne h)
  obtain ⟨F,hu,hb⟩ := Surface.exists_map (f:=period K p) t ht'
  exact ⟨⟨M,D,by omega,F,hb,hu.symm ▸ ht,hu.symm ▸ hD'⟩,hμ⟩

lemma diff_nonneg (j : Shift J) : 0 ≤ (P.D - j.val : ℤ) :=
  sub_nonneg.mpr (j.prop.trans P.large)


lemma k_pos (j) : 0 < P.k j := pow_pos p.prop.pos _
lemma e_pos (j) : 0 < P.e j := mul_pos (P.k_pos _) padE_pos

lemma e_mul (j) : P.e j * P.μ = q ^ (-j.val) * log q := by
  have h : (padE K p : ℝ) ≠ 0 := (Nat.cast_pos.mpr padE_pos).ne'
  have hq := (W.q_pos p).ne'
  rw [e, μ, k, Nat.cast_mul, Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (P.diff_nonneg j),
    sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, inv_pow]
  field_simp

lemma e_anti : StrictAnti P.e := by
  intro i j h
  exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ p.prop.one_lt (by
    have := P.diff_nonneg j; change i.val < j.val at h; omega)) padE_pos

lemma teich_norm : ‖W.ghost 0 (P.map u)‖ = exp (-P.μ) := by
  apply (pow_left_inj₀ (norm_nonneg _) (exp_pos _).le (pow_pos p.prop.pos P.D).ne').mp
  rw [← norm_pow, teich_pow P.teich, zero_add, P.spec, norm_sub_rev,P.radius,
    padRadius, ← exp_nat_mul, μ, Nat.cast_pow, inv_pow]
  congr 1
  have := W.q_pos p
  field_simp

def ζ (j : Shift J) : R →+* Cp p := (W.ghost j.val).comp P.map
def ρ (j) := ‖P.ζ j u‖

lemma ζ_t (j) : P.ζ j u ^ P.k j = v P.t - W.ghost 0 P.c := by
  rw [ζ,RingHom.comp_apply,k,teich_pow P.teich,Int.toNat_of_nonneg (P.diff_nonneg j),
    add_sub_cancel,P.spec]


lemma ρ_k (j) : P.ρ j ^ P.k j = padRadius K p := by
  rw [ρ,← norm_pow,P.ζ_t,norm_sub_rev,P.radius]

lemma ρ_e (j) : P.ρ j ^ P.e j = ‖(p.val : Cp p)‖ := by
  rw [e,pow_mul,P.ρ_k]; exact padRadius_pow

lemma ρ_lt (j) : P.ρ j < 1 :=
  lt_of_not_ge (fun h => (P.ρ_k j |>.trans_lt padRadius_lt).not_ge (one_le_pow₀ h))

lemma ρ_pos (j) : 0 < P.ρ j := by
  apply (norm_nonneg _).lt_of_ne
  intro h
  exact padRadius_pos.ne (by rw [← P.ρ_k j,ρ,← h,zero_pow (P.k_pos _).ne'])

lemma log_ρ (j) : log (P.ρ j) = - P.μ / q ^ (-j.val) := by
  have h := congrArg log (P.ρ_e j)
  rw [log_pow, cp_norm_p, log_inv] at h
  apply (eq_div_iff (zpow_pos (W.q_pos p) _).ne').mpr
  apply mul_left_cancel₀ (Nat.cast_pos (α:=ℝ) |>.mpr (P.e_pos j)).ne'
  rw [← mul_assoc,h,mul_neg,P.e_mul]; ring

private lemma has_mark (j : Shift J) : ∃ x, P.ζ j x = v P.t ∧
    Base.age j.val (con x) = W.ghost 0 P.c := by
  obtain ⟨a,ha⟩ := Base.mem (f:=period K p) (W.phi (-j.val) P.c) (by
    rw [W.phi_phi,add_comm,← W.phi_phi]
    exact congrArg _ P.periodic)


  refine ⟨u ^ P.k j + inB a, ?_, ?_⟩
  · rw [map_add,map_pow,P.ζ_t,ζ,RingHom.comp_apply,P.on_base,ha,W.ghost_phi,
      add_neg_cancel,sub_add_cancel]
  · rw [map_add,map_pow,con_u,zero_pow (P.k_pos _).ne',zero_add,con_inB,Base.age,
      RingHom.comp_apply,ha,W.ghost_phi,add_neg_cancel]

@[no_expose] def mark (j) := (P.has_mark j).choose

lemma ζ_mark (j) : P.ζ j (P.mark j) = v P.t := (P.has_mark j).choose_spec.1
lemma con_mark (j) : Base.age j.val (con (P.mark j)) = W.ghost 0 P.c := (P.has_mark j).choose_spec.2

def β (i : Node K J) := Over.ofL K (P.mark i.1) - Over.ofR R (i.2⁻¹ • P.t)

open Polynomial in
private lemma has_Xi (j : Shift J) : ∃ x, ∏ σ : G, P.β (j,σ⁻¹) = Over.ofL K x := by
  obtain ⟨g,hg⟩ : ∃ g : Polynomial ℤ,
      g.map (algebraMap _ _) = MulSemiringAction.charpoly G P.t :=
    Algebra.IsInvariant.charpoly_mem_lifts ..
  refine ⟨eval₂ (algebraMap ℤ R) (P.mark j) g,?_⟩


  have h : (Over.ofL K).comp (algebraMap ℤ R) = (Over.ofR R).comp (algebraMap ℤ _) :=
    Subsingleton.elim ..
  rw [hom_eval₂,h,← eval₂_map,hg]
  change _ = eval₂RingHom _ _ _
  rw [MulSemiringAction.charpoly,_root_.map_prod]
  simp [β]

@[no_expose] def Xi (j) := (P.has_Xi j).choose

lemma prod_beta_inv (j) : ∏ σ, P.β (j,σ⁻¹) = Over.ofL K (P.Xi j) :=
  (P.has_Xi j).choose_spec

lemma prod_beta (j) : ∏ σ, P.β (j,σ) = Over.ofL K (P.Xi j) := by
  rw [← P.prod_beta_inv]
  exact (Fintype.prod_equiv (Equiv.inv G) _ _ (fun _ => rfl)).symm

lemma Xi_eval (j) (g : R →+* Cp p) :
    g (P.Xi j) = ∏ σ : G, (g (P.mark j) - v (σ P.t)) := by
  rw [← Over.lift_ofL g (v.comp (algebraMap (𝓞 K) K)), ← P.prod_beta_inv,map_prod]
  exact Finset.prod_congr rfl fun σ _ => by
    simp only [β,map_sub,Over.lift_ofL,Over.lift_ofR,inv_inv]
    rfl

lemma strand (j) : Strand (P.ζ j) (P.Xi j) where
  zero := by
    rw [P.Xi_eval,P.ζ_mark]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  bound _ := W.norm_ghost_le ..
  lt := P.ρ_lt _
  pos := P.ρ_pos _
  mass := ⟨j.val, by
    rw [← RingHom.comp_apply,P.Xi_eval,RingHom.comp_apply,P.con_mark]
    exact P.mass⟩


lemma Xi_eq (j) : ∃ a b : R, IsUnit a ∧ IsUnit b ∧
    P.Xi j = (p.val:R) * a - u ^ P.e j * b :=
  (P.strand _).equation _ (P.e_pos _).ne' (P.ρ_e _)

lemma ζ_lifts (j) (x : K) (hx : ‖v x‖ ≤ 1) : v x ∈ (P.ζ j).range :=
  (P.strand _).lifts v _ P.primitive ⟨_,P.ζ_mark j⟩ x hx

lemma Xi_cross {j j'} (hne : j ≠ j') :
    ‖P.ζ j (P.Xi j')‖ = P.ρ j ^ P.e (max j j') := by
  obtain ⟨a,b,ha,hb,h⟩ := P.Xi_eq j'
  have ha' : ‖P.ζ j ((p.val:R) * a)‖ = P.ρ j ^ P.e j := by
    rw [map_mul,map_natCast,norm_mul,((P.strand _).unit_norm _).mp ha,mul_one,P.ρ_e]
  have hb' : ‖P.ζ j (u ^ P.e j' * b)‖ = P.ρ j ^ P.e j' := by
    rw [map_mul,map_pow,norm_mul,norm_pow,((P.strand _).unit_norm _).mp hb,mul_one,ρ]
  have hg : StrictMono (fun i => P.ρ j ^ P.e i) :=
    fun _ _ e => pow_right_strictAnti₀ (P.ρ_pos _) (P.ρ_lt _) (P.e_anti e)
  rw [h,map_sub]


  rcases lt_or_gt_of_ne hne with e|e
  · rw [norm_sub_rev,max_eq_right e.le,← hb']
    apply cp_norm_eq_of_sub_lt
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,ha',hb']
    exact hg e
  · rw [max_eq_left e.le,← ha']
    apply cp_norm_eq_of_sub_lt
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,ha',hb']
    exact hg e

end Loom
end OAI.NumberTheory.RankCircuits.Spindle
