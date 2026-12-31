module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Console
public import OAI.NumberTheory.Langlands.FRep.Test
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Ordinary flag model

Doubled row spaces. For an endomorphism B of a representation X, the two
readings are indicator flags of rear (the second copy) and
graph B = {(B x,x)}. Conjugating B gives an orbit of midpoint flags.
The center is invariant.

Later we compute center distances using the slots from a simple decomposition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Model

open Module Polynomial

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

scoped instance : Ranked (Submodule K V) where
  rk S := finrank K S
  rk_strictMono := by
    intro S T h
    dsimp
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
  rk_sup_add_rk_inf S T := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq S T

theorem rk_eq (S : Submodule K V) : rk S = finrank K S := rfl

private theorem discrete {S T : Submodule K V} (h : rdist S T < 1) : S = T := by
  rw [← rdist_eq_zero]
  refine le_antisymm ?_ (rdist_nonneg ..)
  rw [rdist_eq, rk_eq, rk_eq, sub_nonpos]
  rw [rdist_eq, rk_eq, rk_eq, sub_lt_iff_lt_add, add_comm] at h
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h)

open Filter in
scoped instance : CutOK (Submodule K V) where
  rk_bot := by simp [rk_eq]
  complete S T := by
    let := Ranked.metricSpace (Submodule K V)
    intro f hf hi
    obtain ⟨hne, h⟩ := Metric.cauchy_iff.mp hf
    obtain ⟨s, hs, hd⟩ := h 1 one_pos
    obtain ⟨x, hxs, hxi⟩ := nonempty_of_mem (inter_mem hs (le_principal_iff.mp hi))
    exact ⟨x, hxi, fun _ hu => mem_of_superset hs (fun y hy =>
      discrete (hd x hxs y hy) ▸ mem_of_mem_nhds hu)⟩

theorem finite (F : cube (Submodule K V)) : F.val.FiniteStep := by
  refine Set.Finite.of_injOn (f := fun S : Submodule K V => finrank K S)
    (fun S _ => S.finrank_le) ?_ (Set.finite_Iic (finrank K V))
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ he
  rcases le_total a b with h | h
  · exact (Submodule.eq_of_le_of_finrank_eq (F.val.ge_antitone h) he.symm).symm
  · exact Submodule.eq_of_le_of_finrank_eq (F.val.ge_antitone h) he

theorem rk_map {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : V →ₗ[K] W} (hf : Function.Injective f) (S : Submodule K V) :
    rk (S.map f) = rk S := by
  have h : Function.Injective (f.comp S.subtype) := hf.comp S.subtype_injective
  have e := LinearMap.finrank_range_of_inj h
  rw [LinearMap.range_comp, Submodule.range_subtype] at e
  rw [rk_eq, rk_eq, e]

def graph (B : End K V) : Submodule K (V × V) :=
  LinearMap.range (B.prod LinearMap.id)

abbrev rear (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  graph (0 : End K V)

omit [FiniteDimensional K V] in
theorem mem_graph (B : End K V) (z : V × V) :
    z ∈ graph B ↔ B z.2 = z.1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · exact fun he => ⟨_, Prod.ext he rfl⟩

omit [FiniteDimensional K V] in
theorem mem_rear (z : V × V) :
    z ∈ rear K V ↔ z.1 = 0 :=
  (mem_graph _ z).trans eq_comm

theorem rk_graph (B : End K V) : rk (graph B) = finrank K V := by
  rw [rk_eq, graph, LinearMap.finrank_range_of_inj]
  exact fun _ _ h => congrArg Prod.snd h

theorem rk_hits (B : End K V) : rk (rear K V ⊓ graph B) = rk B.ker := by
  let f := LinearMap.inr K V V
  have he : rear K V ⊓ graph B = B.ker.map f := by
    ext z
    rw [Submodule.mem_inf, mem_rear, mem_graph]
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨z.2, LinearMap.mem_ker.mpr (he.trans hz), Prod.ext hz.symm rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, LinearMap.mem_ker.mp hx⟩
  rw [he, rk_map (show Function.Injective f from fun _ _ h => congrArg Prod.snd h)]

theorem ranks_sum (B : End K V) :
    rk B.range + rk B.ker = finrank K V := by
  rw [rk_eq, rk_eq]
  exact_mod_cast LinearMap.finrank_range_add_finrank_ker B

theorem dist_rear_graph (B : End K V) :
    dist (tag (rear K V)) (tag (graph B)) ^ 2 = 2 * rk B.range := by
  rw [dist_tag, rk_hits, rear, rk_graph, rk_graph]
  linarith only [ranks_sum B]

variable {G : Type} [Group G] (X : FRep K G)

abbrev double := Submodule K (X × X)

def action (g : G) : X × X →ₗ[K] X × X := (X.ρ g).prodMap (X.ρ g)

theorem bij (g : G) : Function.Bijective (X.ρ g) :=
  (Module.End.isUnit_iff _).mp ((Group.isUnit g).map X.ρ)

theorem bij_action (g : G) : Function.Bijective (action X g) :=
  (bij X g).prodMap (bij X g)

def spin (g : G) : double X ≃o double X :=
  Submodule.orderIsoMapComapOfBijective _ (bij_action X g)

theorem rk_spin (g : G) (z : double X) : rk (spin X g z) = rk z :=
  rk_map (bij_action X g).injective _

theorem spin_graph (g : G) {b d : End K X} (h : ∀ x, X.ρ g (b x) = d (X.ρ g x)) :
    spin X g (graph b) = graph d := by
  apply eq_of_le_of_rk_ge
  · rintro _ ⟨⟨y,x⟩, he, rfl⟩
    rw [mem_graph]
    change _ ∈ graph b at he
    rw [mem_graph] at he
    change b x = y at he
    change d (X.ρ g x) = X.ρ g y
    rw [← h, he]
  · rw [rk_spin, rk_graph, rk_graph]

theorem spin_rear (g : G) : spin X g (rear K X) = rear K X :=
  spin_graph X g (by simp)

def ray (a : G) (p : Polynomial K) : double X := graph (aeval (X.ρ a) p)

theorem pass (a g : G) (p : Polynomial K) (x : X) :
    X.ρ g ((aeval (X.ρ a) p) x) =
      (aeval (X.ρ (g * a * g⁻¹)) p) (X.ρ g x) := by
  apply FRep.intertwine_aeval
  intro y
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    inv_mul_cancel_right]

theorem spin_ray (a g : G) (p : Polynomial K) :
    spin X g (ray X a p) = ray X (g * a * g⁻¹) p :=
  spin_graph X g (pass X a g p)

theorem dist_ray (a : G) (p : Polynomial K) :
    dist (tag (rear K X)) (tag (ray X a p)) ^ 2 = 2 * X.testRank a p :=
  dist_rear_graph _

theorem testRank_conj (a g : G) (p : Polynomial K) :
    X.testRank (g * a * g⁻¹) p = X.testRank a p := by
  have e := (isometry_rotate (spin X g) (rk_spin X g)).dist_eq
    (tag (rear K X)) (tag (ray X a p))
  rw [rotateTag, rotateTag, spin_rear, spin_ray] at e
  have e' := congrArg (· ^ 2) e
  rw [dist_ray, dist_ray] at e'
  exact_mod_cast mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e'

def center (a : G) (p : Polynomial K) : cube (double X) :=
  fuse (fun _ : G => rear K X) (fun g => ray X (g * a * g⁻¹) p)

theorem invariant (a : G) (p : Polynomial K) (g : G) (t : ℝ) :
    spin X g ((center X a p).val.ge t) = (center X a p).val.ge t := by
  apply fuse_fixed _ (rk_spin X g)
  intro j
  exact ⟨g⁻¹ * j, spin_rear X g, by rw [spin_ray]; simp [mul_assoc]⟩

theorem simple_slot (Y : FRep K G) (u : Y →ₗ[K] X × X)
    (he : ∀ g x, action X g (u x) = u (Y.ρ g x)) (hs : Y.Simple)
    (a : G) (p : Polynomial K) (t) :
    (center X a p).val.ge t ⊓ u.range = ⊥ ∨ u.range ≤ (center X a p).val.ge t := by
  let S := (center X a p).val.ge t
  let T : Y.Subrep := ⟨S.comap u, by
    intro g x hx
    change u (Y.ρ g x) ∈ (center X a p).val.ge t
    rw [← invariant X a p g]
    exact ⟨_, hx, he g x⟩⟩
  let : IsSimpleOrder Y.Subrep := hs
  rcases eq_bot_or_eq_top T with he | he
  · left
    apply le_bot_iff.mp
    rintro _ ⟨hx, x, rfl⟩
    have hx' : x ∈ T := hx
    rw [he] at hx'
    rw [show x = 0 from hx', map_zero]
    exact zero_mem _
  · right
    rintro _ ⟨x, rfl⟩
    change x ∈ T
    rw [he]
    trivial

variable {I : Type} {Y : I → FRep K G}

structure Rack (V : Type) [AddCommGroup V] [Module K V] (Y : I → FRep K G) where
  embed (i) : Y i →ₗ[K] V
  pull (i) : V →ₗ[K] Y i
  same (i x) : pull i (embed i x) = x
  cross {i j} : i ≠ j → ∀ x, pull i (embed j x) = 0

namespace Rack

variable (r : Rack V Y)

abbrev slot (i) := (r.embed i).range

omit [FiniteDimensional K V] in
theorem inj (i) : Function.Injective (r.embed i) :=
  Function.LeftInverse.injective (r.same i)

theorem rk_slot (i) : rk (r.slot i) = (Y i).dim := by
  rw [rk_eq, slot, LinearMap.finrank_range_of_inj (r.inj _)]
  rfl

theorem console [Fintype I] (hp : ∀ i, 0 < (Y i).dim) : Console r.slot := by
  refine ⟨finite, fun j => ?_, fun S => ?_⟩
  · rw [rk_slot]
    exact_mod_cast hp j
  let Z i := S ⊓ r.slot i
  let f : (∀ i, Z i) →ₗ[K] S :=
    ∑ i, (Submodule.inclusion (show Z i ≤ S from inf_le_left)).comp (LinearMap.proj i)
  have he (x : ∀ i, Z i) (i) : r.pull i (f x) = r.pull i (x i) := by
    rw [show f x = _ from LinearMap.sum_apply _ _ _]
    rw [Submodule.coe_sum, map_sum, Finset.sum_eq_single i]
    · rfl
    · intro j _ hji
      change r.pull i (x j) = 0
      obtain ⟨z, hz⟩ := (x j).property.2
      rw [← hz, r.cross hji.symm]
    simp
  have inv (x : ∀ i, Z i) (i) : r.embed i (r.pull i (f x)) = x i := by
    obtain ⟨z, hz⟩ := (x i).property.2
    rw [he, ← hz, same]
  have hi : Function.Injective f := by
    intro x y h
    funext i
    exact Subtype.ext (by rw [← inv, h, inv])
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hb
  simp only [total, rk_eq]
  exact_mod_cast hb

def both : Rack (V × V) (fun i : Bool × I => Y i.2) where
  embed i := (cond i.1 (LinearMap.inr K V V) (LinearMap.inl K V V)).comp (r.embed i.2)
  pull i := (r.pull i.2).comp (cond i.1 (LinearMap.snd K V V) (LinearMap.fst K V V))
  same := by rintro ⟨_ | _,i⟩ x <;> exact r.same i x
  cross := by
    rintro ⟨_ | _,i⟩ ⟨_ | _,j⟩ h x
    · exact r.cross (fun e => h (Prod.ext rfl e)) x
    · exact map_zero (r.pull i)
    · exact map_zero (r.pull i)
    · exact r.cross (fun e => h (Prod.ext rfl e)) x

end Rack

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Model

end
end

/-!
## Model center distances

Take slots from a simple decomposition in each of the two registers.
Compute meter values on midpoint flags by finding subspaces of guaranteed
dimensions; lower bounds sum up to the total meter. Thus these are also
the center meters and they determine center distances, by irreducibility.

When simple i occurs with multiplicity its dimension, its contribution
to squared distance is (change in test rank)^2 / 2.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Model

open Module

variable {K G : Type} [Field K] [Group G] {I : Type}
    {X : FRep K G} {Y : I → FRep K G}

def Carries (r : Rack X Y) : Prop :=
  ∀ i g x, r.embed i ((Y i).ρ g x) = X.ρ g (r.embed i x)

theorem rack [Finite I] (h : X.Iso (FRep.pi Y)) :
    ∃ r : Rack X Y, Carries r := by
  classical
  obtain ⟨e⟩ := h.symm
  let r : Rack X Y := {
    embed := fun i => e.toLinearMap.comp (FRep.single Y i).toLinearMap
    pull := fun i => (FRep.proj Y i).toLinearMap.comp e.symm.toLinearMap
    same := by simp
    cross := by intro i j hij x; simp [hij] }
  refine ⟨r, fun i g x => ?_⟩
  exact (congrArg e ((FRep.single Y i).isIntertwining _ _ g x)).trans (e.isIntertwining _ _ g _)

variable {r : Rack X Y}

theorem both_pass (hr : Carries r) (i : Bool × I) (g : G) (x : Y i.2) :
    action X g (r.both.embed i x) = r.both.embed i ((Y i.2).ρ g x) := by
  rcases i with ⟨_ | _, i⟩
  · exact Prod.ext (hr i g x).symm (map_zero (X.ρ g))
  · exact Prod.ext (map_zero (X.ρ g)) (hr i g x).symm

variable (a : G) (p : Polynomial K)

/-- First half-lower bound: range in join. -/
theorem lower_front (hr : Carries r) (i) :
    (Y i).testRank a p ≤
      rk ((rear K X ⊔ ray X a p) ⊓ r.both.slot (false, i)) := by
  let B := Polynomial.aeval ((Y i).ρ a) p
  change rk B.range ≤ _
  rw [← rk_map (r.both.inj (false, i))]
  apply rk_mono
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨?_, ⟨_, rfl⟩⟩
  refine Submodule.mem_sup.mpr ⟨(0, -r.embed i x), (mem_rear _).mpr rfl,
    (r.embed i (B x), r.embed i x), ?_, Prod.ext (zero_add _) (neg_add_cancel _)⟩
  exact (mem_graph ..).mpr (FRep.intertwine_aeval _ (hr i a) p x).symm

theorem lower_rear (hr : Carries r) (i) :
    2 * ((Y i).dim : ℝ) - (Y i).testRank a p ≤
      rk (rear K X ⊓ ray X a p ⊓ r.both.slot (true, i)) +
      rk ((rear K X ⊔ ray X a p) ⊓ r.both.slot (true, i)) := by
  have he : r.both.slot (true, i) ≤ rear K X := by
    rintro _ ⟨x, rfl⟩
    exact (mem_rear _).mpr rfl
  rw [inf_eq_right.mpr (he.trans (le_sup_left (b := ray X a p))), Rack.rk_slot]
  let B := Polynomial.aeval ((Y i).ρ a) p
  have hh : 2 * ((Y i).dim : ℝ) - rk B.range = rk B.ker + (Y i).dim := by
    unfold FRep.dim
    linarith only [ranks_sum B]
  refine hh.le.trans (add_le_add_left ?_ _)
  rw [← rk_map (r.both.inj (true, i))]
  apply rk_mono
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨he ⟨_, rfl⟩, (mem_graph ..).mpr ?_⟩, ⟨_, rfl⟩⟩
  change (Polynomial.aeval (X.ρ a) p) (r.embed i x) = 0
  rw [← FRep.intertwine_aeval _ (hr i a), show B x = 0 from hx, map_zero]

def value (Y : I → FRep K G) (j : Bool × I) : ℝ :=
  let v : ℝ := (Y j.2).testRank a p / (2 : ℝ)
  cond j.1 ((Y j.2).dim - v) v

variable [Fintype I]

theorem value_sum (Y : I → FRep K G) :
    ∑ j, value a p Y j = ∑ i, ((Y i).dim : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [value]

theorem locked (hi : X.Iso (FRep.pi Y)) (hs : ∀ i, (Y i).Simple) (hr : Carries r) :
    Locked r.both.slot (center X a p) (value a p Y) := by
  apply (r.both.console (fun j => (hs j.2).dim_pos)).fuse_locked
  · rintro g ⟨_ | _, i⟩
    · change 2 * ((Y i).testRank a p / (2 : ℝ)) ≤ _
      have e := lower_front (g * a * g⁻¹) p hr i
      rw [testRank_conj] at e
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact e.trans (le_add_of_nonneg_left (rk_nonneg _))
    · change 2 * (((Y i).dim : ℝ) - (Y i).testRank a p / (2 : ℝ)) ≤ _
      have e := lower_rear (g * a * g⁻¹) p hr i
      rw [testRank_conj] at e
      rw [mul_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact e
  · intro g
    rw [rear, ray, rk_graph, rk_graph, value_sum]
    have hd : X.dim = ∑ i, (Y i).dim := hi.dim.trans (FRep.dim_pi Y)
    change (X.dim : ℝ) + X.dim = _
    rw [hd, Nat.cast_sum, two_mul]
  · intro t j
    exact simple_slot X _ _ (both_pass hr j) (hs j.2) _ _ _

theorem dist_center_pi (hi : X.Iso (FRep.pi Y)) (hs : ∀ i, (Y i).Simple)
    (b : G) (q : Polynomial K) :
    dist (center X a p) (center X b q) ^ 2 =
      ∑ i, (((Y i).testRank a p : ℝ) - (Y i).testRank b q)^2 / 2 / (Y i).dim := by
  obtain ⟨r, hr⟩ := rack hi
  rw [(r.both.console (fun j => (hs j.2).dim_pos)).dist_locked
    (locked a p hi hs hr) (locked b q hi hs hr)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rack.rk_slot, Rack.rk_slot]
  simp only [value, Bool.cond_true, Bool.cond_false]
  ring

theorem copies_sigma (Y : I → FRep K G) (n : I → ℕ) :
    (FRep.pi fun i => (Y i).copies (n i)).Iso (FRep.pi fun j : Σ i, Fin (n i) => Y j.1) := by
  let e : (FRep.pi fun i => (Y i).copies (n i)) ≃ₗ[K]
      (FRep.pi fun j : Σ i, Fin (n i) => Y j.1) :=
    { toFun := fun x j => x j.1 j.2
      invFun := fun x i j => x ⟨i, j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨.mk e (fun _ => rfl)⟩

public theorem dist_center
    (hi : X.Iso (FRep.pi fun i => (Y i).copies (Y i).dim))
    (hs : ∀ i, (Y i).Simple) (b : G) (q : Polynomial K) :
    dist (center X a p) (center X b q) ^ 2 =
      ∑ i, (((Y i).testRank a p : ℝ) - (Y i).testRank b q)^2 / 2 := by
  rw [dist_center_pi _ _ (hi.trans (copies_sigma ..)) (fun j => hs j.1),
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (show ((Y i).dim : ℝ) ≠ 0 from by exact_mod_cast (hs i).dim_pos.ne')]

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Model
