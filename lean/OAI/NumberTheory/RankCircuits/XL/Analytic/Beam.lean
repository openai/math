module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Diagonal
public import OAI.NumberTheory.RankCircuits.XL.Auto.Generate

/-!
# Extending the positive rational action

We extend it to the kernel of dpos (the adelic determinant
adjusted by a positive rational), by strong approximation.
Then check compatibility with the diagonal Galois action.

-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Auto Filter Topology

variable {g h : GA} {N : ℕ} [NeZero N] {x : X}

/-- Rational approximants to g. -/
def toward (g : GA) := comap irat (𝓝 g)

lemma toward_map (g : GA) : Tendsto irat (toward g) (𝓝 g) :=
  tendsto_comap

lemma toward_ne (hg : dpos g = 1) : (toward g).NeBot :=
  comap_neBot fun _ => exists_irat_mem hg

lemma toward_mul (g h : GA) :
    Tendsto (fun p => p.1 * p.2) (toward g ×ˢ toward h) (toward (g*h)) := by
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def] using
    ((toward_map g).comp tendsto_fst).mul ((toward_map h).comp tendsto_snd)

omit [NeZero N] in
lemma toward_full (g : GA) :
    ∀ᶠ u in toward g, g⁻¹ * irat u ∈ (Level.full N).ga :=
  ((toward_map g).const_mul g⁻¹).eventually
    ((Level.good_full N).isOpen_ga.mem_nhds (by rw [inv_mul_cancel]; exact one_mem _))

lemma toward_full_eq (hx : x ∈ full N) {u}
    (hu : g⁻¹ * irat u ∈ (Level.full N).ga) :
    ∀ᶠ v in toward g, ratAct v x = ratAct u x := by
  filter_upwards [toward_full (N := N) g] with v hv
  have e := mul_mem (inv_mem hu) hv
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
    ← map_inv, ← map_mul] at e
  have he := congrArg (ratAct u) (ratAct_fixed hx e)
  rwa [← ratAct_mul, mul_inv_cancel_left] at he

lemma beam_exists (hg : dpos g = 1) :
    ∃ f : X →+* X, ∀ x, ∀ᶠ u in toward g, ratAct u x = f x := by
  have := toward_ne hg
  have h (x : X) : ∃ y, ∀ᶠ u in toward g, ratAct u x = y := by
    obtain ⟨n,hn,hx⟩ := full_cover x
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨u,hu⟩ := (toward_full (N := n) g).exists
    exact ⟨_, toward_full_eq hx hu⟩
  choose f hf using h
  exact ⟨{
    toFun := f
    map_zero' := by obtain ⟨u,hu⟩ := (hf 0).exists; rw [← hu, map_zero]
    map_one' := by obtain ⟨u,hu⟩ := (hf 1).exists; rw [← hu, map_one]
    map_add' a b := by
      obtain ⟨u,ha,hb,h⟩ := ((hf a).and ((hf b).and (hf (a+b)))).exists
      rw [← ha, ← hb, ← h, map_add]
    map_mul' a b := by
      obtain ⟨u,ha,hb,h⟩ := ((hf a).and ((hf b).and (hf (a*b)))).exists
      rw [← ha, ← hb, ← h, map_mul]
  }, hf⟩

/-- The kernel action (no semantics intended off kernel). -/
def beamAct (g : GA) : X →+* X :=
  Classical.epsilon fun f => ∀ x, ∀ᶠ u in toward g, ratAct u x = f x

lemma beam_limit (hg : dpos g = 1) (x) :
    ∀ᶠ u in toward g, ratAct u x = beamAct g x :=
  Classical.epsilon_spec (beam_exists hg) x

lemma beam_near (hg : dpos g = 1) (hx : x ∈ full N) {u}
    (hu : g⁻¹ * irat u ∈ (Level.full N).ga) :
    beamAct g x = ratAct u x := by
  have := toward_ne hg
  obtain ⟨_,h,h'⟩ := ((beam_limit hg x).and (toward_full_eq hx hu)).exists
  exact h.symm.trans h'

lemma beam_rat (u : QG) (x) : beamAct (irat u) x = ratAct u x := by
  obtain ⟨n,hn,hx⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  exact beam_near (dpos_irat u) hx (by rw [inv_mul_cancel]; exact one_mem _)

lemma beam_one (x) : beamAct 1 x = x := by
  rw [← map_one irat, beam_rat, ratAct_one]

lemma beam_mul (hg : dpos g = 1) (hh : dpos h = 1) (x) :
    beamAct (g*h) x = beamAct g (beamAct h x) := by
  have := toward_ne hg
  have := toward_ne hh
  have hgh : dpos (g*h) = 1 := by rw [map_mul, hg, hh, one_mul]
  obtain ⟨⟨u,v⟩,e,e₁,e₂⟩ :=
    (((toward_mul g h).eventually (beam_limit hgh x)).and
      ((tendsto_fst.eventually (beam_limit hg (beamAct h x))).and
        (tendsto_snd.eventually (beam_limit hh x)))).exists
  rw [← e, ratAct_mul, e₂, e₁]

lemma beam_fixed (hg : dpos g = 1) (hx : x ∈ full N)
    (hm : g ∈ (Level.full N).ga) : beamAct g x = x :=
  (beam_near hg hx (u := 1) (by rw [map_one, mul_one]; exact inv_mem hm)).trans
    (ratAct_one _)

/-- Smoothness on kernel. -/
lemma beam_loc (hg : dpos g = 1) (x) :
    ∀ᶠ h in 𝓝 g, dpos h = 1 → beamAct h x = beamAct g x := by
  obtain ⟨n,hn,hx⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  have near : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ (Level.full n).ga :=
    ((tendsto_id (α := GA) (x := 𝓝 g)).const_mul g⁻¹).eventually
      ((Level.good_full n).isOpen_ga.mem_nhds (by rw [inv_mul_cancel]; exact one_mem _))
  filter_upwards [near] with h hm hh
  have h' : dpos (g⁻¹*h) = 1 := by rw [map_mul, map_inv, hg, hh, inv_one, one_mul]
  calc
    _ = beamAct g (beamAct (g⁻¹*h) x) := by
      rw [← beam_mul hg h', mul_inv_cancel_left]
    _ = _ := by rw [beam_fixed h' hx hm]

lemma beam_sg {k} (hk : KA.det k = 1) (hx : x ∈ full N) {γ}
    (hγ : KA.res N (sgK γ) = KA.res N k) :
    beamAct (ig k) x = sgAct γ x := by
  apply beam_near ((dpos_ig k).trans hk) hx
  rw [irat_sgQ, ← map_inv, ← map_mul, Level.ig_mem_ga,
    Level.mem_full, map_mul, map_inv, hγ, inv_mul_cancel]

/-! ### Compatibility with the diagonal

Prove the crucial conjugation identity for
* integral special linear (from the MCurve Galois rule),
* positive prime diagonal (from rescaling q),
then extend by density.
-/

open OAI.NumberTheory.Transcendence.MixedTate.Modular (red)

omit [NeZero N] in
lemma red_mat (γ : SG) :
    (red N γ).val = GL2.mat (sg (ZMod N) γ) := by
  change _ = GL2.mat (GL2.map _ (GL2.ofSL γ))
  rw [GL2.mat_map, GL2.mat_ofSL]
  rfl

omit [NeZero N] in
lemma diag_mat (u : (ZMod N)ˣ) : diag u = GL2.mat (GL2.diagD u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

private lemma twist_identity {R : Type*} [CommRing R] (u : Rˣ)
    {x y : GL2 R} (h : GL2.diagA u * x * (GL2.diagA u)⁻¹ = y) :
    x⁻¹ * GL2.diagD u = GL2.diagD u * y⁻¹ := by
  apply mul_left_cancel (a := GL2.diagA u)
  rw [← mul_assoc _ (GL2.diagD u), GL2.diagA_mul_diagD, (GL2.scalar_commute ..).eq,
    ← GL2.diagA_mul_diagD, ← h]
  group

lemma matches_conj (σ : Gal(ℂ/ℚ)) (u : UnitHat)
    (hu : UnitHat.res N u = cyc N σ.toRingEquiv) {γ δ : SG}
    (he : KA.res N (sgK δ) = KA.res N (KA.diagA u * sgK γ * (KA.diagA u)⁻¹)) :
    Matches N σ.toRingEquiv γ⁻¹ δ⁻¹ := by
  rw [map_mul, map_mul, map_inv, res_sgK, res_sgK, KA.res_diagA, hu] at he
  rw [Matches, twist_eq, red_mat, red_mat, diag_mat, ← map_mul, ← map_mul, map_inv, map_inv,
    twist_identity _ he.symm]

/-- Conjugate by an integral diagonal. -/
def twistA (u : UnitHat) : GA →* GA :=
  (MulAut.conj (ig (KA.diagA u))).toMonoidHom

lemma twistA_eq (u) (g) :
    twistA u g = ig (KA.diagA u) * g * (ig (KA.diagA u))⁻¹ := rfl

lemma twistA_dpos (u) (g) : dpos (twistA u g) = dpos g := by
  rw [twistA_eq, map_mul, map_mul, map_inv, mul_comm _ (dpos g), mul_inv_cancel_right]

lemma twistA_prime (u) (q) :
    twistA u (irat (QG.primeA q)) = irat (QG.primeA q) := by
  rw [twistA_eq, mul_inv_eq_iff_eq_mul]
  apply GA.ext
  intro p
  simp
  rw [qrat_primeA, ← map_mul, ← map_mul, mul_comm]

lemma line_prime (q : Nat.Primes) : Line (QG.primeA q) q.val 0 := by
  simpa [QG.primeA] using line_of_upper (QG.primeA q) (by simp [QG.primeA])

variable [Weighted]
variable (σ : Gal(ℂ/ℚ)) (u : UnitHat)

lemma diag_prime (q : Nat.Primes) (x) :
    diagAct σ (ratAct (QG.primeA q) x) = ratAct (QG.primeA q) (diagAct σ x) := by
  apply (ratAct (QG.primeA q)⁻¹).injective
  rw [← diagAct_line (by rw [inv_inv]; exact line_prime q),
    ← ratAct_mul, ← ratAct_mul, inv_mul_cancel, ratAct_one, ratAct_one]

lemma diag_sg (hu : UnitHat.res N u = cyc N σ.toRingEquiv)
    (γ : SG) (hx : x ∈ full N) :
    diagAct σ (sgAct γ x) =
      beamAct (twistA u (irat (sgQ γ))) (diagAct σ x) := by
  let k := KA.diagA u * sgK γ * (KA.diagA u)⁻¹
  have hk : KA.det k = 1 := by simp [k]
  obtain ⟨δ,hδ⟩ := exists_sgK_res hk N
  rw [twistA_eq, irat_sgQ, ← map_mul, ← map_inv, ← map_mul,
    beam_sg hk (diagAct_full hx σ) hδ]
  exact diagAct_sg hx (matches_conj σ u hu hδ)

lemma diag_rat
    (hu : ∀ (n : ℕ) [NeZero n], UnitHat.res n u = cyc n σ.toRingEquiv)
    (r : QG) :
    ∀ x, diagAct σ (ratAct r x) =
      beamAct (twistA u (irat r)) (diagAct σ x) := by
  have hk (a) := (twistA_dpos u (irat a)).trans (dpos_irat a)
  induction r using QG.induction_prime with
  | sg γ =>
    intro x
    obtain ⟨n,hn,hx⟩ := full_cover x
    have : NeZero n := ⟨hn.ne'⟩
    exact diag_sg σ u (hu n) γ hx
  | prime q =>
    intro x
    rw [twistA_prime, beam_rat, diag_prime]
  | mul a b ha hb =>
    intro x
    rw [ratAct_mul, ha, hb, map_mul, map_mul, beam_mul (hk a) (hk b)]
  | inv a ha =>
    intro x
    apply (beamAct (twistA u (irat a))).injective
    rw [← ha, ← ratAct_mul, ← beam_mul (hk a) (hk a⁻¹),
      ← map_mul, ← map_mul, mul_inv_cancel, ratAct_one, map_one, map_one, beam_one]

lemma diag_beam
    (hu : ∀ (n : ℕ) [NeZero n], UnitHat.res n u = cyc n σ.toRingEquiv)
    (hg : dpos g = 1) (x) :
    diagAct σ (beamAct g x) = beamAct (twistA u g) (diagAct σ x) := by
  have := toward_ne hg
  have ht : Tendsto (fun r => twistA u (irat r)) (toward g) (𝓝 (twistA u g)) :=
    ((toward_map g).const_mul _).mul_const _
  obtain ⟨r, hr, e⟩ := ((beam_limit hg x).and
    (ht.eventually (beam_loc ((twistA_dpos u g).trans hg) (diagAct σ x)))).exists
  rw [← hr, diag_rat σ u hu, e ((twistA_dpos ..).trans (dpos_irat r))]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
