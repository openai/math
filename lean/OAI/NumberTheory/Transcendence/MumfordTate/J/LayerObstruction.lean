module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerLog
import OAI.NumberTheory.Transcendence.Arith.Local.Tate

/-! # No detection

Suppose a linear combination of character differentials
kills the space of interest. For each weight, test Hodge–Tate
against the corresponding linear combination of character logs.
A nonvanishing weighted sum would make log-cyclotomic a
coboundary (resp. approximate coboundary over inertia).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Layer

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]

open Depth Arith.Local Filter Topology PadicComplex

variable {p : Nat.Primes} {m : ℕ} {G : Model n}

local notation "q" => Qpbar p
local notation "ι" => algebraMap q ℂ_[p]

variable {μ : Cochar n qbar} {B d r a : ℕ} {ν : Fin r → Cochar n (Qpbar p)}
    {wt : Fin r → Fin m → ℤ} {eqns : Fin a → Eqn n (Qpbar p)}
  {χ : Fin m → Eqn n (Qpbar p)} {c : Fin m → Qpbar p} {g : GQp p}

def Fixes (g : GQp p) (χ : Fin m → Eqn n q) (c : Fin m → q) : Prop :=
  (∀ i, g (c i) = c i) ∧ (∀ i, MvPolynomial.map g.toRingHom (χ i) = χ i)

section
omit [DecidableEq n] [Fintype n]

lemma fixes_unram (χ : Fin m → Eqn n (UR.O p)) (c : Fin m → UR.O p) (hg : g ∈ inertia p) :
    Fixes g (eqs (UR.inc p) χ) (UR.inc p ∘ c) := by
  have e (x : UR.O p) : g (UR.inc p x) = UR.inc p x := (mem_unram p).mp x.val.prop g hg
  refine ⟨fun i ↦ e (c i), fun i ↦ ?_⟩
  rw [eqs,MvPolynomial.map_map,
    show g.toRingHom.comp (UR.inc p) = UR.inc p from RingHom.ext e]

lemma fixes_open (χ : Fin m → Eqn n q) (c : Fin m → q)
    {D : Subgroup (GQp p)} (hD : IsOpen (D : Set (GQp p))) :
    ∃ E ≤ D, IsOpen (E : Set (GQp p)) ∧ ∀ g ∈ E, Fixes g χ c := by
  have he (x : q) : ∀ᶠ g : GQp p in 𝓝 1, g x = x :=
    eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) 1
  have hm (f : Eqn n q) : ∀ᶠ g : GQp p in 𝓝 1, MvPolynomial.map g.toRingHom f = f := by
    induction f using MvPolynomial.induction_on with
    | C x =>
      filter_upwards [he x] with g hg
      rw [MvPolynomial.map_C, show g.toRingHom x = x from hg]
    | add f h hf hh =>
      filter_upwards [hf, hh] with g e1 e2
      rw [map_add,e1,e2]
    | mul_X f i hf =>
      filter_upwards [hf] with g e1
      rw [map_mul,e1,MvPolynomial.map_X]
  have h : ∀ᶠ g : GQp p in 𝓝 1, g ∈ D ∧ Fixes g χ c :=
    Eventually.and (hD.mem_nhds D.one_mem)
      (Eventually.and (eventually_all.mpr fun i ↦ he (c i))
        (eventually_all.mpr fun i ↦ hm (χ i)))
  obtain ⟨L,hf,hL⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp h
  exact ⟨_, fun _ hg ↦ (hL hg).1, L.fixingSubgroup_isOpen, fun _ hg ↦ (hL hg).2⟩

lemma Fixes.weight (h : Fixes g χ c) (v : Fin m → ℤ) :
    g • ι (weightSum c v) = ι (weightSum c v) := by
  rw [← algebraMap_gqp_apply]
  simp [weightSum, h.1]

end

lemma Fixes.eval (h : Fixes g χ c) (x : GL n ℂ_[p]) :
    g • logSum χ c x = logSum χ c (GeneralLinearGroup.map (galCp p g) x) := by
  rw [logSum,logSum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul', ← algebraMap_gqp_apply,h.1,smul_log]
  have comp : (galCp p g).comp ι = (ι).comp g.toRingHom :=
    RingHom.ext fun z ↦ (algebraMap_gqp_apply g z).symm
  have mp := atGL_map (galCp p g) (eqs ι χ i) x
  rw [eqs,MvPolynomial.map_map,comp,← MvPolynomial.map_map,h.2] at mp
  rw [eqs, mp]
  rfl

variable {K : IntermediateField ℚ ℂ} {ρ : GK K →* GL n ZHat}

lemma logSum_weight (lc : LocalCert G μ p B d ν wt eqns χ)
    (c : Fin m → q) (j) (t) :
    logSum χ c (((ν j).base ℂ_[p]).hom t) = ι (weightSum c (wt j)) * log t.val := by
  rw [logSum,weightSum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lc.completed.weight j i, Units.val_zpow_eq_zpow_val, log_zpow,map_mul,map_intCast,mul_assoc]

lemma cyc_log (g : GQp p) :
    log (cycCp p g).val =
      algebraMap ℚ_[p] ℂ_[p] (Padic.log ((cyc p g : ℤ_[p]) : ℚ_[p])) := by
  rw [← log_algebraMap, IsScalarTower.algebraMap_apply ℚ_[p] q ℂ_[p]]
  rfl

lemma coboundary
    (rep : IsRep G ρ)
    (lc : LocalCert G μ p B d ν wt eqns χ)
    {j} {σ} (hj : μ.map σ = ν j) {D} (ht : HasHT G μ ρ p σ D)
    (c : Fin m → q) :
    ∃ v : ℂ_[p], ∀ g, ∀ hg : g ∈ D, Fixes g χ c →
      g • v - v +
        ι (weightSum c (wt j)) * algebraMap ℚ_[p] ℂ_[p] (Padic.log ((cyc p g : ℤ_[p]) : ℚ_[p])) =
      - logSum χ c (glc p (localRep ρ p (resK K σ ⟨g,ht.le hg⟩))) := by
  obtain ⟨U,hU,e⟩ := ht.comparison
  refine ⟨logSum χ c U, fun g hg fix ↦ ?_⟩
  have t := congr_arg (logSum χ c) (e g hg)
  have inG (τ) : localRepCp ρ p τ ∈ G.pts ℂ_[p] :=
    G.map_mem _ (rep.localRep_mem p τ)
  rw [logSum_mul _ lc.completed.isGroup lc.completed.char (inG _) (G.map_mem _ hU),
    Cochar.atCp,hj,
    logSum_mul _ lc.completed.isGroup lc.completed.char hU (lc.completed.mem j _),
    logSum_weight lc, Units.val_inv_eq_inv_val, log_inv, cyc_log, mul_neg, ← sub_eq_add_neg] at t
  rw [fix.eval]
  rw [eq_sub_of_add_eq' t]
  abel

lemma no_detection_slope (rep : IsRep G ρ) (ht : HT G μ ρ)
    (lc : LocalCert G μ p B d ν wt eqns χ) :
    ¬ Detected wt χ (slopeSpace p (localRep ρ p).range) := by
  rintro ⟨c,kills,j,ne⟩
  obtain ⟨σ,hj⟩ := lc.orbit j
  obtain ⟨D,hD,htD⟩ := ht p σ
  obtain ⟨E,le,hE,fix⟩ := fixes_open χ c hD
  obtain ⟨v,hv⟩ := coboundary rep lc hj htD c
  apply ne
  rw [← map_eq_zero (ι)]
  refine log_cyc_weight E hE v _ (fun g hg ↦ (fix g hg).weight _) ?_
  intro g hg
  rw [hv _ (le hg) (fix g hg), neg_eq_zero]
  refine logSum_zero c ?_ lc kills _ ⟨_,rfl⟩
  rintro _ ⟨τ,rfl⟩
  exact rep.localRep_mem p τ

lemma no_detection_layer (hp : 11 ≤ p.val)
    (rep : IsRep G ρ) (ht : HTLarge G μ ρ p)
    {χ : Fin m → Eqn n (UR.O p)}
    (lc : LocalCert G μ p B d ν wt eqns (eqs (UR.inc p) χ))
    (hc : CoprimeRed (inertiaImage ρ p)) :
    ¬ Detected wt (eqs (UR.red p) χ) (layerSpace p (inertiaImage ρ p)) := by
  rintro ⟨c,kills,j,ne⟩
  obtain ⟨c,rfl⟩ : ∃ a, UR.red p ∘ a = c := by
    choose a e using fun i ↦ UR.surjective_red (c i)
    exact ⟨a,funext e⟩
  obtain ⟨σ,hj⟩ := lc.orbit j
  obtain ⟨v,hv⟩ := coboundary rep lc hj (ht σ) (UR.inc p ∘ c)
  apply ne
  rw [weightSum_map, UR.red_zero, ← weightSum_map]
  refine log_cyc_weight_lt hp v _ (fun g hg ↦ (fixes_unram χ c hg).weight _) ?_
  intro g hg
  rw [hv _ hg (fixes_unram χ c hg), norm_neg]
  refine logSum_bound (rep.inertiaImage_subset p) c lc (.inr ⟨le_rfl,by omega⟩)
    hc kills _ ⟨_,inertiaAt_le p σ ?_,rfl⟩
  exact ⟨g,hg,rfl⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J.Layer
