module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtModify
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PMTSpec

/-!
# Reduction to cycle period systems

Given Y integral, after modifying and splitting, the Galois action becomes
a period system. This uses descent through the inclusion: solving B X = A
is tested on evaluations. Conversely, potential semistability of the system
implies that of the input representation, via B evaluated at patch 0.

A Tate twist handles arbitrary Y.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Pmt

open Arith.Local Deep

namespace Modification

variable {p : ℕ} [Fact p.Prime] (M : Model p) {h : ℕ}

/-- Division property for the embedding into the positive de Rham ring. -/
lemma divides_lift (i : ZMod h) (y : BDPlus p) (N : ℕ) (x : M.A)
    (he : M.eval x = M.eval (M.tCycle h i)^N * y) : ∃ z, M.eval z = y := by
  have pu : IsUnit (p : M.A) := by
    rw [← map_natCast (algebraMap ℚ_[p] M.A)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).map _
  induction N generalizing x with
  | zero => exact ⟨x, by simpa using he⟩
  | succ N ih =>
    rw [pow_succ', mul_assoc] at he
    have div : M.t ∣ x := by
      rw [M.dvd_iff, M.θ_eq, he, map_mul, ← M.θ_eq, Model.tCycle, map_mul, M.θ_t, mul_zero,
        zero_mul]
    obtain ⟨x',hx⟩ : M.tCycle h i ∣ x := dvd_trans (by
      rw [Model.tCycle]
      simpa using mul_dvd_mul ((pu.pow i.val).dvd (a := 1)) (dvd_refl M.t)) div
    rw [hx, map_mul] at he
    exact ih x' (mul_left_cancel₀
      ((map_ne_zero_iff _ M.eval_injective).mpr (tCycle_ne M i)) he)

/-- Multiplication by a nonzero annulus function induces the topology on its image. -/
lemma cont_of_mul {X : Type} [TopologicalSpace X] (f : X → M.A) (a : M.A) (ha : a ≠ 0)
    (hf : Continuous (fun x => a * f x)) : Continuous f := by
  have iso : Isometry (fun x => (M.lo x, M.hi x)) := Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      ← map_sub, ← map_sub, ← M.norm_A]
  have ep (g : M.A →ₐ[ℚ_[p]] M.L) (inj : Function.Injective g) (c : Continuous g) :
      Continuous (fun x => g (f x)) :=
    ((c.comp hf).div_const (g a)).congr fun x => by
      rw [Function.comp_apply, map_mul, mul_div_cancel_left₀ _
        ((map_ne_zero_iff _ inj).mpr ha)]
  exact iso.isEmbedding.continuous_iff.mpr
    ((ep _ M.lo_injective M.continuous_lo).prodMk (ep _ M.hi_injective M.continuous_hi))

variable {n : Type} [Fintype n] [DecidableEq n]

lemma solve {w} {B V : Matrix n n (M.C h)} {N} (hb : Pair M w B V N)
    {G : Type} [TopologicalSpace G]
    (A : G → Matrix n n (M.C h)) (cont : Continuous A)
    (X : ZMod h → G → Matrix n n (BDPlus p))
    (hx : ∀ i g, B.map (ev M i) * X i g = (A g).map (ev M i)) :
    ∃ T : G → Matrix n n (M.C h),
      (∀ i g, (T g).map (ev M i) = X i g) ∧ (∀ g, B * T g = A g) ∧ Continuous T := by
  have point (i) (g) (j k : n) : ∃ z, M.eval z = X i g j k := by
    have e : (V * A g).map (ev M i) = (ev M i (M.tCycle h))^N • X i g := by
      rw [Matrix.map_mul, ← hx, ← mul_assoc, ← Matrix.map_mul, hb.left, mm_smul, mm_one,
        Matrix.smul_mul, one_mul, map_pow]
    exact divides_lift M i _ N ((V * A g) j k i) congr($e j k)
  choose z hz using point
  let T : G → Matrix n n (M.C h) := fun g => .of fun j k i => z i g j k
  have He (i g) : (T g).map (ev M i) = X i g := Matrix.ext (hz i g)
  have Hm (g) : B * T g = A g :=
    m_ev_ext M fun i => by rw [Matrix.map_mul, He, hx]
  refine ⟨T, He, Hm, ?_⟩
  have c : Continuous (fun g => (M.tCycle h ^ N) • T g) :=
    ((continuous_const (y := V)).mul cont).congr fun g => by
      rw [Pi.mul_apply, ← Hm, ← mul_assoc, hb.left, Matrix.smul_mul, one_mul]
  exact continuous_matrix fun j k => continuous_pi fun i =>
    cont_of_mul M _ _ (pow_ne_zero N (tCycle_ne M i))
      ((continuous_apply i).comp (c.matrix_elem j k))

omit [Fintype n] [DecidableEq n] in
lemma base_map {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℚ_[p] R] [Algebra ℚ_[p] S]
    (f : R →ₐ[ℚ_[p]] S) (X : Matrix n n ℚ_[p]) :
    (X.map (algebraMap ℚ_[p] R)).map f = X.map (algebraMap ℚ_[p] S) :=
  Matrix.ext fun _ _ => f.commutes _

variable {G : OpenSubgroup (GQp p)}

include M in
lemma integral (split : Splitting) (sp : SystemsPotential)
    (ρ : G → Matrix n n ℚ_[p]) (cont : Continuous ρ)
    (Y : Matrix n n (BDPlus p)) (hy : Y.det ≠ 0)
    (yg : ∀ g : G, (ρ g).map (algebraMap ℚ_[p] _) * Y.map (onD g.val) = Y) :
    Potential (fun g => (ρ g).map (algebraMap ℚ_[p] _)) := by
  obtain ⟨h,hh,w,B,V,N,hb,he⟩ := modify M split Y hy
  have : NeZero h := ⟨hh.ne'⟩
  choose P hp he using he
  let ρC g := (ρ g).map (algebraMap ℚ_[p] (M.C h))
  have bρ g : Balanced 0 0 (ρC g) := by
    intro j k
    change M.Homogeneous _ (algebraMap _ _ (ρ g j k))
    rw [Pi.zero_apply, Pi.zero_apply, sub_self, Algebra.algebraMap_eq_smul_one]
    exact Model.Homogeneous.one.smul _
  let A g := ρC g * B.map (onC M g.val)
  have ca : Continuous A :=
    (cont.matrix_map (continuous_algebraMap _ _)).mul ((continuous_onC M B).comp continuous_subtype_val)
  have u (i) (g : G) := mm_unit (onD g.val) (hp i)
  let X i g := P i * (u i g).unit⁻¹.val
  have xp (i) (g : G) : X i g * (P i).map (onD g.val) = P i :=
    (u i g).unit.inv_mul_cancel_right _
  have xe i g : B.map (ev M i) * X i g = (A g).map (ev M i) := by
    apply (u i g).mul_right_cancel
    unfold A ρC
    rw [mul_assoc, xp, he, Matrix.map_mul, base_map, m_ev_on, mul_assoc,
      ← Matrix.map_mul, he, yg]
  obtain ⟨T, ht, bt, ct⟩ := solve M hb A ca X xe
  have sys : IsSystem w T :=
    { cont := ct
      balanced g := hb.cancel (by rw [bt]; exact (bρ g).mul (hb.bal.act _))
      trivial i := ⟨P i, hp i, fun g => by dsimp only; rw [ht, xp]⟩ }
  refine (sp sys).transfer hb.good (fun g => ?_)
  have e := congrArg (fun x => Matrix.map x (evB M 0)) (bt g)
  dsimp only [A, ρC] at e
  rw [Matrix.map_mul, Matrix.map_mul, base_map, m_evB_on] at e
  exact e.symm

omit [DecidableEq n] in
lemma clear_matrix (Y : Matrix n n (BD p)) :
    ∃ (m : ℕ) (Z : Matrix n n (BDPlus p)), Z.map (BD.inc p) = (BD.t (eps p))^m • Y := by
  choose d hd using fun i j => BD.exhaustive (Y i j)
  obtain ⟨b,hb⟩ := (Set.finite_range (Function.uncurry d)).bddBelow
  let m := (-b).toNat
  have h (i j) := (BD.fil_zero _).mp (BD.fil_anti p (by
    have : b ≤ d i j := hb (Set.mem_range_self (i,j))
    unfold m; omega) (BD.mul_fil (BD.t_pow_fil (eps p) m) (hd i j)))
  choose z hz using h
  exact ⟨m, .of z, Matrix.ext hz⟩

lemma twist_scalar (m : ℕ) :
    ∃ c : GQp p → ℚ_[p], Continuous c ∧ ∀ g,
      (algebraMap ℚ_[p] (BD p)) (c g) * onB g (BD.t (eps p)^m) = BD.t (eps p)^m := by
  let χ (g : GQp p) : ℚ_[p] := ↑(cyc p g).val
  have hn g : χ g ≠ 0 := PadicInt.coe_ne_zero.mpr (cyc p g).ne_zero
  have hc : Continuous χ :=
    (continuous_algebraMap ℤ_[p] ℚ_[p]).comp (Units.continuous_val.comp (continuous_cyc p))
  refine ⟨fun g => (χ g)⁻¹ ^ m, (hc.inv₀ hn).pow _, fun g => ?_⟩
  have e : onB g (BD.t (eps p)) = algebraMap _ _ (χ g) * BD.t (eps p) := BD.act_t_qp ..
  rw [map_pow, map_pow, ← mul_pow, e, ← mul_assoc]
  rw [← map_mul, inv_mul_cancel₀ (hn g), map_one, one_mul]

include M in
lemma general (split : Splitting) (sp : SystemsPotential)
    (ρ : G → Matrix n n ℚ_[p]) (cont : Continuous ρ)
    (Y : Matrix n n (BD p)) (hy : IsUnit Y)
    (yg : ∀ g : G, (ρ g).map (algebraMap ℚ_[p] _) * Y.map (onB g.val) = Y) :
    Potential (fun g => (ρ g).map (algebraMap ℚ_[p] _)) := by
  obtain ⟨m,Z,hz⟩ := clear_matrix Y
  obtain ⟨c,hc,e⟩ := twist_scalar (p := p) m
  let σ (g : G) := c g.val • ρ g
  have sc : Continuous σ := (hc.comp continuous_subtype_val).smul cont
  let a := BD.t (eps p)^m
  have ha : a ≠ 0 := pow_ne_zero _ (BD.t_ne _)
  have zn : Z.det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hy
    rw [← map_ne_zero_iff _ (BD.inj p), mm_det, hz, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ha) hy
  have zg (g : G) : (σ g).map (algebraMap ℚ_[p] _) * Z.map (onD g.val) = Z := by
    apply Matrix.map_injective (BD.inj p)
    have A : ((σ g).map (algebraMap ℚ_[p] _)).map (BD.inc p) =
        (σ g).map (algebraMap ℚ_[p] (BD p)) := Matrix.ext fun _ _ => inc_alg _
    have L : (Z.map (onD g.val)).map (BD.inc p) = (Z.map (BD.inc p)).map (onB g.val) :=
      Matrix.ext fun _ _ => (onB_inc g.val _).symm
    dsimp only
    rw [Matrix.map_mul, A, L, hz]
    unfold σ
    rw [mm_smul, mm_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, yg]
  have good : Good (BS p) (a⁻¹ • (1 : Matrix n n (BD p))) :=
    Good.scalar (t_pow_BS m).2 (t_pow_BS m).1 (mul_inv_cancel₀ ha)
  refine (integral M split sp σ sc Z zn zg).transfer good (fun g => ?_)
  have inv : onB g.val a⁻¹ = a⁻¹ * algebraMap ℚ_[p] (BD p) (c g.val) := by
    apply mul_right_cancel₀ (show onB g.val a ≠ 0 from (map_ne_zero_iff _ (onB g.val).injective).mpr ha)
    rw [← map_mul, inv_mul_cancel₀ ha, map_one, mul_assoc,
      show algebraMap _ _ (c g.val) * onB g.val a = a from e g.val, inv_mul_cancel₀ ha]
  dsimp only [σ]
  rw [mm_smul, mm_one, inv, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one, mm_smul,
    smul_smul]

end Modification

theorem assemblyStep_monodromy (models : Models) (split : Splitting)
    (sp : SystemsPotential) : PotentialMonodromy := by
  intro p _ n _ _ H hH ρ cont triv
  obtain ⟨Y,-,yg⟩ := triv
  obtain ⟨M⟩ := models p
  let G : OpenSubgroup (GQp p) := ⟨H,hH⟩
  obtain ⟨K,h,P,⟨hp,Q,hq,pq⟩,hg⟩ :=
    Modification.general M split sp (fun g : G => (ρ g).val) (Units.continuous_val.comp cont)
      Y.val Y.isUnit (fun g => congrArg Units.val (yg g))
  exact ⟨K.toSubgroup, h, K.isOpen', ⟨P,Q,pq,mul_eq_one_comm.mp pq⟩, ⟨hp,hq⟩,
    fun g => Units.ext (hg g)⟩

end OAI.NumberTheory.Transcendence.FF.Pmt
