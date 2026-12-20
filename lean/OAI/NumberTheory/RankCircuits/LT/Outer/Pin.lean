module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Monthly
public import OAI.NumberTheory.RankCircuits.LT.Outer.Satellite
public import OAI.NumberTheory.RankCircuits.XL.Seed.Cottage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open Sys Auto Classic

namespace GPin

abbrev tune := tuning trio

lemma injective : Function.Injective tune := by
  refine (injective_iff_map_eq_zero tune).mpr (fun x e => ?_)
  rw [← norm_eq_zero,← norm_algebra,← beam_tuning]
  change ‖beam trio (tune x)‖ = 0
  simp [e]

lemma letters : ∃ A : Set ℤ_[trio], A.Finite ∧ alphabet ⊆ tune '' A := by
  obtain ⟨r,_,hr⟩ := trio_sqrt (x := -2) (by rw [map_neg,map_ofNat]; decide)
  refine ⟨{2,-2,0,1,-1,r,-r},by simp, ?_⟩
  intro y hy
  simp only [alphabet,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_ofPred_eq] at hy
  have : tune r ^ 2 = -2 := by rw [← map_pow,hr,map_neg,map_ofNat]
  simp only [Set.image_insert_eq,Set.image_singleton,Set.mem_insert_iff,Set.mem_singleton_iff,
    map_neg,map_ofNat,map_zero,map_one]
  rcases hy with (rfl|rfl|rfl|rfl|rfl)|e
  all_goals try tauto
  exact .inr (.inr (.inr (.inr (.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans this.symm))))))

def half : GQ →* ℤ_[trio] := uh.comp (chi trio)
def delta (g : GQ) : ℤ_[trio] := (tee ↑(cycl₁ trio g) : ℤ)

lemma tune_delta (g) : tune (delta g) = sign g := by
  rw [delta,map_intCast,sign_eq,ω_apply]

lemma det (g) : chi trio g = half g ^ 2 * delta g := by
  have sq : delta g ^ 2 = 1 := injective (by rw [map_pow,tune_delta,map_one,sign_sq])
  change _ = uh _ ^ 2 * _
  have red : PadicInt.toZMod (chi trio g) = (cycl₁ trio g : ZMod trio) := rfl
  rw [uh_sq,red,← delta,mul_comm (delta _),mul_assoc,← pow_two,sq,mul_one]

def lift (y : Primes → ℤ_[trio]) (q : Primes) : ℤ_[trio] :=
  half (Fr q) * y q

variable {o : Oct} {t : Primes → ℂ} {S : Set Primes} {y : Primes → ℤ_[trio]}

structure Letters (t : Primes → ℂ) (S : Set Primes) (y : Primes → ℤ_[trio]) : Prop where
  fin : (Set.range y).Finite
  agrees (q) : q ∈ S → tune (y q) = t q

lemma letters_available (m : Menu o t S) : ∃ y, Letters t S y := by
  obtain ⟨A,f,h⟩ := letters
  have pick q : ∃ z ∈ insert 0 A, q ∈ S → tune z = t q := by
    by_cases b : q ∈ S
    · obtain ⟨z,hz,e⟩ := h (m.mem q b)
      exact ⟨z,Or.inr hz,fun _ => e⟩
    exact ⟨0,Or.inl rfl,fun h => (b h).elim⟩
  choose y hy e using pick
  exact ⟨y,(f.insert _).subset (by rintro _ ⟨q,rfl⟩; exact hy q),e⟩

lemma Letters.integral (l : Letters t S y) {a}
    (d : Depleted t S a) {n : ℕ} (pos : 0 < n) : a n ∈ tune.range := by
  refine rough_rec (P := fun i => a i ∈ tune.range) ?_ ?_ pos (rough_all _)
  · rw [d.one]; exact one_mem _
  intro p _ k hk _ mem down
  by_cases hp : p ∈ S
  · rw [eq_sub_of_add_eq (d.good p hp k hk)]
    refine sub_mem (mul_mem (show t p ∈ tune.range from ⟨_,l.agrees p hp⟩) mem) ?_
    split
    next dv =>
      refine mul_mem ?_ (down dv)
      rw [tri_eq,ω_apply]
      exact intCast_mem _ _
    exact zero_mem _
  rw [d.bad p hp k hk]
  exact zero_mem _

lemma budding [Cottage] (m : Menu o t S) (l : Letters t S y) (good : GoodOne t S) :
    ∃ N, 0 < N ∧ Bud trio N (lift y) := by
  obtain ⟨N,f,hn,dvd,ch,d⟩ := good
  refine ⟨N,hn,Cottage.raise hn dvd ⟨0,dvd_mul_right ..⟩ f
    (fun g hg => (ch g hg).trans (by rw [tri_eq]; rfl)) (t := y) ⟨d.one,?_,?_⟩ ?_⟩

  · intro n
    change ‖beam trio ((UpperHalfPlane.qExpansion 1 f).coeff n)‖ ≤ 1
    rcases n.eq_zero_or_pos with rfl|p
    · rw [CuspFormClass.qExpansion_coeff_zero f one_pos
        (OAI.NumberTheory.Transcendence.MixedTate.Modular.one_period N)]
      simp
    obtain ⟨z,e⟩ := l.integral d p
    rw [← e, tune, beam_tuning,norm_algebra]
    exact PadicInt.norm_le_one _
  · filter_upwards [m.cofin] with q h n p
    have eq := d.good q h n p
    rw [tri_eq,← l.agrees q h] at eq
    exact eq
  · filter_upwards [eventually_cofinite_ne trio] with q h
    rw [lift,half,MonoidHom.comp_apply,chi_Fr h]

lemma matchq (m : Menu o t S) (l : Letters t S y)
    {g : GQ} (hg : g ∈ o.quats)
    {q : Primes} (hq : q ∈ S) (s) (eq : o.ρ (conjFr q s) = o.ρ g) :
    tune (y q) = o.tr g := by
  have c : conjFr q s ∈ o.quats := by
    change o.ρ _ ∈ palm
    rw [eq]; exact hg
  have a := Subgroup.Normal.conj_mem (H := o.quats) inferInstance _ c s⁻¹
  simp [conjFr,mul_assoc] at a
  rw [l.agrees q hq,(m.reply q hq).raw a, ← o.tr_eq eq,conjFr,o.spell.conj]

open scoped Topology

lemma rho_local (o : Oct) (g : GQ) : ∀ᶠ f in 𝓝 g, o.ρ f = o.ρ g :=
  (IsLocallyConstant.iff_eventually_eq _).mp o.local_rho g

/-- Diagnostic via quaternion commutator (cf. XL Sys Chime). -/
lemma ready [Chebot] (m : Menu o t S) (l : Letters t S y) :
    Tympanum.Ready (lift y) := by
  refine ⟨by decide, fun N hN => ?_⟩
  have : NeZero N := ⟨hN⟩
  obtain ⟨a,qa⟩ := o.quarter_exists
  obtain ⟨b,_,anti⟩ := o.partner qa
  let g := b*a*(a*b)⁻¹
  have e : o.ρ g = -1 := by
    unfold g; rw [map_mul,map_mul,anti,map_inv,map_mul,neg_mul,mul_inv_cancel]
  have hg := o.scalar_mem (Or.inr e)
  have kill : cyclHat g = 1 := by
    unfold g
    rw [map_mul,map_mul,mul_comm (cyclHat b),map_inv,map_mul,mul_inv_cancel]
  have u : ∀ᶠ f in 𝓝 g, UnitHat.res N (cyclHat f) = 1 := by
    apply ((UnitHat.continuous_res N).comp continuous_cyclHat).continuousAt.eventually
      (p := (· = 1))
    simp [kill]

  refine ((frequently_conjFr g ((rho_local o g).and u)).and_eventually
    ((large_not_dvd hN).and (show ∀ᶠ q in cofinite, q ∈ S from m.cofin))).mono ?_
  rintro q ⟨⟨s,eq,hu⟩,nd,hq⟩
  refine ⟨?_,?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one, ← knows.res N nd s,hu]
    rfl
  have ne : q ≠ trio := by rintro rfl; exact m.away hq
  have tr : y q = -2 := injective (by rw [matchq m l hg hq s eq,o.tr_scalar_neg e,map_neg,map_ofNat])
  have c : (q.val : ZMod trio) = 1 := by
    rw [← knows.mod ne s, ← o.det_rho, eq]
    exact palm_det hg
  have h : PadicInt.toZMod (half (Fr q)) = 1 :=
    uh_red ((Group.isUnit _).map _)
  rw [← residue_ne_iff, lift,tr,map_sub,map_mul,h,map_neg,map_ofNat,
    map_add,map_natCast,c,map_one]
  decide

end GPin

open GPin Analytic

theorem Satellite.tepee [Chebot] [Cottage] [Germs] [Sparks] [Cofree] [Width] [Fiber.Spec]
    (satellite : Satellite) : Tepee := by
  intro o
  obtain ⟨t,S,m,good⟩ := satellite o
  obtain ⟨y,l⟩ := letters_available m
  obtain ⟨N,pos,bud⟩ := budding m l good
  have : NeZero N := ⟨pos.ne'⟩
  have r := ready m l
  obtain ⟨β,glean,prod⟩ := harvest (fun n => (stereo_bud bud r.diag n).month r)
    half (continuous_uh.comp (chi_continuous _)) y l.fin (Eventually.of_forall fun _ => rfl)
    delta det
  let b (g) := tune (β g)
  have eq g (hg : g ∈ o.quats) : b g = o.tr g := by
    obtain ⟨q,s,⟨e,rho⟩,ag,hq⟩ := choose_conjFr g
      ((glean.smooth g).and (rho_local o g))
      (glean.agrees.and (show ∀ᶠ q in cofinite, q ∈ S from m.cofin))
    rw [show b g = tune (β g) from rfl, ← e, ag]
    exact matchq m l hg hq s rho
  have spell : Spell b := by
    refine ⟨(eq _ (one_mem _)).trans o.spell.one, ?_⟩
    intro g h
    unfold b
    rw [← map_mul,prod,map_add,map_mul,tune_delta]

  have late : ∀ᶠ q in cofinite, t q = b (Fr q) := by
    filter_upwards [m.cofin,glean.agrees] with q hq e
    have := e 1
    rw [conjFr, one_mul, inv_one,mul_one] at this
    unfold b
    rw [this,l.agrees q hq]
  refine ⟨t,S,m,good,?_⟩
  rcases o.rigid spell eq with h|h
  · exact .inl (late.mono fun q e => e.trans (h _))
  right
  filter_upwards [late,eventually_cofinite_ne trio] with q e ne
  rw [e,h,Fr,sign_frob ne]

end OAI.NumberTheory.RankCircuits.LT.Outer
