module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Compact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Filter

/-- Price bound at one profile. -/
def Cost (v : Profile) {X : Type} (L : Layout Plane X) (t : X → ℂ) (c : ℝ) : Prop :=
  v.ρ L t ≤ 2 ^ c

variable {X Y : Type} {v : Profile} {c d : ℝ} {L : Layout Plane X} {M : Layout Plane Y}
variable {t t' : X → ℂ} {u : Y → ℂ}

lemma flatTest_iff : FTP L t c ↔ ∀ v : Profile, v.Tight → Cost v L t c :=
  Profile.ftp_iff

namespace Cost

lemma mono (h : Cost v L t c) (le : c ≤ d) : Cost v L t d :=
  le_trans h (Real.rpow_le_rpow_of_exponent_le (by norm_num) le)

lemma congr (h : Cost v L t c) (e : ∀ x, t x = t' x) : Cost v L t' c :=
  (funext e : t = t') ▸ h

lemma of_forall (h : ∀ ε : ℝ, 0 < ε → Cost v L t (c + ε)) : Cost v L t c := by
  have e : Continuous (fun ε => (2 : ℝ) ^ (c + ε)) :=
    continuous_const.rpow (continuous_const.add continuous_id) (fun _ => .inl (by norm_num))
  unfold Cost
  simpa using ge_of_tendsto (e.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (eventually_mem_nhdsWithin.mono fun _ => h _)

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma zero (v : Profile) (L : Layout Plane X) (c : ℝ) : Cost v L 0 c := by
  unfold Cost
  rw [v.zero]
  positivity

lemma pure (hp : L.Pure t) : Cost v L t 0 := by simpa [Cost] using v.le_one hp

lemma log_le (ht : t ≠ 0) : Cost v L t c ↔ v.log L t ≤ c := by
  rw [Cost, ← v.rpow_log L ht, Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)]

lemma smul (h : Cost v L t c) (z : ℂ) : Cost v L (z • t) c := (v.smul_le L t z).trans h

lemma res (h : Cost v L t c) (hr : L.Res t M u) : Cost v M u c :=
  (v.mono hr).trans h

lemma mul_pure (h : Cost v L t c) (hp : L.Pure t') : Cost v L (fun x => t x * t' x) c :=
  h.res (Layout.res_mul _ hp)

lemma pull (h : Cost v L t c) {f : Y → X} (hf : M.Local L f) :
    Cost v M (fun y => t (f y)) c := h.res (Layout.res_pull _ hf)

lemma tmul' (h : Cost v L t c) (k : Cost v M u d) :
    Cost v (L.prod M) (tmul t u) (c + d) := by
  rw [Cost, v.mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul h k (v.nonneg ..) (by positivity)

lemma mul (h : Cost v L t c) (k : Cost v L t' d) :
    Cost v L (fun x => t x * t' x) (c + d) :=
  (h.tmul' k).pull (L.local_id.prod L.local_id)

lemma contract {Z : Type} [Fintype Z] [Nonempty Z] {N : Layout Plane Z} {t : X × Z → ℂ}
    (h : Cost v (L.prod N) t c) : Cost v L (fun x => ∑ z, t (x,z)) c :=
  h.res (Layout.res_contract ..)

lemma act {Z : Type} [Fintype Z] [Nonempty Z] {N : Layout Plane Z}
    {t : Z → ℂ} {k : Z × X → ℂ}
    (h : Cost v N t c) (hk : Cost v (N.prod L) k d) :
    Cost v L (fun x => ∑ z, t z * k (z,x)) (c+d) :=
  ((h.pull (L.local_snd N)).mul (hk.pull ((L.local_snd N).prod (L.local_fst N)))).contract

lemma pow (h : Cost v L t c) (n : ℕ) : Cost v (L.pow n) (tpow t n) (c * n) := by
  rw [Cost, v.pow, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  exact pow_le_pow_left₀ (v.nonneg ..) h _

lemma of_pow {n : ℕ} (hn : 0 < n)
    (h : Cost v (L.pow n) (tpow t n) (c * n)) : Cost v L t c := by
  rw [Cost, v.pow, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)] at h
  exact le_of_pow_le_pow_left₀ hn.ne' (by positivity) h

variable {I : Type} [Fintype I]

lemma pi {Z : I → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {N : ∀ i, Layout Plane (Z i)} {a} {p : I → ℝ}
    (h : ∀ i, Cost v (N i) (a i) (p i)) :
    Cost v (Layout.pi N) (tpi a) (∑ i, p i) := by
  rw [Cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg ..) (fun i _ => h i)

variable {S : Finset Plane}

lemma sum {a : I → X → ℂ} (hS : L.supp ⊆ S) (h : ∀ i, Cost v L (a i) c) :
    Cost v L (∑ i, a i) (c + v.overhead S * bits I) := v.bound_sum hS h

lemma add (h : Cost v L t c) (k : Cost v L t' c) (hS : L.supp ⊆ S) :
    Cost v L (t+t') (c + v.overhead S) := v.bound_add hS h k

lemma any (hS : L.supp ⊆ S) (t : X → ℂ) :
    Cost v L t (v.overhead S * bits X) := v.bound_any hS t

lemma share (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] :
    Cost v (broadcast S A) (shared S A ℂ) (v.overhead S * bits A) := (v.sh_eq_exp S A).le

lemma payback (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] :
    Cost v (L.prod (broadcast S A)) (tmul t (shared S A ℂ)) (c + v.overhead S * bits A) ↔
      Cost v L t c := by
  change Cost v (L.prod (sh S A)) .. ↔ _
  rw [Cost, v.mul, v.sh_eq_exp, Real.rpow_add (by norm_num : (0:ℝ)<2),
    mul_le_mul_iff_left₀ (by positivity)]
  rfl

lemma wire' (hv : v.Tight) (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
    Cost v (Layout.wire a b A) (wire A ℂ) (dist a b * bits A) := by
  rw [Cost, v.wire_eq, hv]

lemma move (hv : v.Tight) {a : Plane} (b : Plane)
    {t : X × Y → ℂ} (h : Cost v (L.prod (Layout.atom a Y)) t c) :
    Cost v (L.prod (Layout.atom b Y)) t (c + dist a b * bits Y) := by
  let := Fintype.ofFinite Y
  let A := Layout.atom a Y
  let B := Layout.atom b Y
  have h1 : ((L.prod B).prod A).Local (L.prod A) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ r => ⟨r.1.1, r.2⟩
  have h2 : ((L.prod B).prod A).Local (Layout.wire a b Y) (fun p => (p.2,p.1.2)) :=
    fun _ _ _ r => ⟨r.2,r.1.2⟩
  refine (((h.pull h1).mul ((wire' hv a b Y).pull h2)).contract).congr ?_
  simp [wire]

lemma weighted [Nonempty I] (hS : L.supp ⊆ S) (hp : 0 < v.overhead S)
    (a : I → X → ℂ) (p : I → ℝ) (h : ∀ i, Cost v L (a i) (p i)) :
    Cost v L (∑ i, a i)
      (v.overhead S * Real.logb 2 (∑ i, (2:ℝ) ^ (p i / v.overhead S))) := by
  unfold Cost
  rw [mul_comm (v.overhead S), Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [← Real.rpow_le_rpow_iff (v.nonneg ..) (by positivity) (inv_pos.mpr hp),
    Real.rpow_rpow_inv (by positivity) hp.ne']
  refine (v.sum_le hS a hp).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [div_eq_mul_inv, Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  exact Real.rpow_le_rpow (v.nonneg ..) (h i) (by positivity)

lemma weighted_bound [Nonempty I] (hp : 0 < d)
    (p : I → ℝ) (h : ∀ i, p i ≤ c) :
    d * Real.logb 2 (∑ i, (2:ℝ) ^ (p i / d)) ≤ c + d * bits I := by
  rw [mul_comm d, ← le_div_iff₀ hp, Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      add_div, mul_div_cancel_left₀ _ hp.ne', Real.rpow_add (by norm_num : (0:ℝ)<2),
      rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (h i) hp.le))

lemma closed (hv : v.Good) (L : Layout Plane X) (c : ℝ) : IsClosed {t | Cost v L t c} := by
  apply isClosed_of_closure_subset
  intro t ht
  refine of_forall (fun ε he => ?_)
  obtain ⟨n, hn, span⟩ := ((eventually_gt_atTop 0).and (Profile.eventually_span L he)).exists
  apply of_pow hn
  let cheap := {w | Cost v L w c}
  let A := (fun w => tpow w n) '' cheap
  apply span _ hv c A
  · rintro _ ⟨_, _, rfl⟩
    exact isSymmetric_tpow _ _
  · rintro _ ⟨_, hw, rfl⟩
    exact pow hw n
  let D := Submodule.span ℂ A
  have cont : Continuous (fun w : X → ℂ => tpow w n) := by
    refine continuous_pi (fun x => ?_)
    simp only [tpow_apply]
    fun_prop
  refine closure_minimal ?_
    (D.closed_of_finiteDimensional.preimage cont) ht
  exact fun w hw => Submodule.subset_span ⟨w,hw,rfl⟩

lemma comap (e : Y ≃ X) :
    Cost v (L.comap e) (t ∘ e) c ↔ Cost v L t c := by
  rw [Cost, Cost, v.equiv e (L.local_comap e) (T := t) (U := t ∘ e) (fun _ => rfl)]

lemma single (h : L.supp.Subsingleton) (t : X → ℂ) : Cost v L t 0 := by
  obtain ⟨a, ha⟩ : ∃ a, L.supp ⊆ {a} := by
    rcases L.supp.eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact ⟨0, by simp [e]⟩
    · exact ⟨x, fun _ hy => h hy hx⟩
  apply pure
  refine Layout.At.pure (s := a) (fun x y r => congrArg t <| L.separate fun b => ?_)
  by_cases hb : b ∈ L.supp
  · have e : b = a := ha hb
    exact e.symm ▸ r
  exact L.rel_of_notMem hb x y

end Cost

/-! ### Plane symmetries -/

def relocate (f : Plane → Plane) (v : Profile) : Profile where
  ρ L := v.ρ (L.map f)
  nonneg _ _ := v.nonneg _ _
  zero _ := v.zero _
  mono h := v.mono (h.map f)
  prod _ _ := by rw [Layout.map_pi, v.prod]
  weak S := by
    obtain ⟨c, hc, h⟩ := v.weak (S.image f)
    refine ⟨c, hc, fun L hL => h _ ?_⟩
    rw [Layout.supp_map, Finset.coe_image]
    exact Set.image_mono hL

lemma relocate_tight {f : Plane → Plane} (hf : Isometry f)
    (hv : v.Tight) : (relocate f v).Tight := by
  intro a b
  apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective
  have e := (relocate f v).wire_eq a b Bool
  rw [bits_bool,mul_one] at e
  dsimp only
  rw [← e]
  change v.ρ ((Layout.wire a b Bool).map f) _ = _
  rw [Layout.wire, Layout.map_prod, Layout.map_atom, Layout.map_atom]
  change v.ρ (Layout.wire _ _ _) _ = _
  rw [v.wire_eq, bits_bool, mul_one, hv, hf.dist_eq]

lemma flatTest_map (h : FTP L t c) {f : Plane → Plane} (hf : Isometry f) :
    FTP (L.map f) t c :=
  flatTest_iff.mpr fun _ hv => flatTest_iff.mp h _ (relocate_tight hf hv)

lemma flatTest_price [TPComplete] [BlockObstruction]
    [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ) (ht : t ≠ 0) :
    ∃ p, 0 ≤ p ∧ ∀ c, (FTP L t c ↔ p ≤ c) := by
  let A := {x | ∃ v : Profile, v.Tight ∧ x = v.log L t}
  obtain ⟨w, hw⟩ := Profile.exists_tight
  have mw : w.log L t ∈ A := ⟨_, hw, rfl⟩
  let S := L.finite_supp.toFinset
  have sub : L.supp ⊆ S := by simp [S]
  have bd : BddAbove A := by
    refine ⟨width S * bits X, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [← Cost.log_le ht, ← hu.overhead]
    exact Cost.any sub t
  refine ⟨sSup A, (w.log_nn L t).trans (le_csSup bd mw), fun c => ?_⟩
  simp_rw [flatTest_iff, Cost.log_le ht, csSup_le_iff bd ⟨_,mw⟩]
  exact ⟨by rintro h _ ⟨_, hv, rfl⟩; exact h _ hv,
    fun h _ hv => h _ ⟨_, hv, rfl⟩⟩

/-! ### Test upper bound -/

lemma endpoints : dist plus minus = 1 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  norm_num [plus, minus, Fin.sum_univ_two]

lemma Test.upper_tp (τ : Test) : TP τ.sites τ.Y τ.value := by
  let M := τ.sites.prod (Layout.atom (u τ.η) τ.Sym)
  have hl : M.Local (Layout.wire plus minus τ.Pass) (fun z => z.1.1) :=
    fun _ _ _ r => r.1.1
  have hk : M.Local (Layout.triple (u τ.η) plus minus τ.Sym) (fun z => (z.2,z.1.2.1)) :=
    fun _ _ _ r => ⟨r.2, r.1.2.1⟩
  have hp : M.At (u τ.η) (fun z => -z.2 + z.1.2.2.1) :=
    fun x y h => by dsimp only; rw [h.2 rfl, h.1.2.2.1 rfl]
  have hq : M.At (TensorCost.v τ.η) (fun z => z.1.2.2.2.1) :=
    fun _ _ r => r.1.2.2.2.1 rfl
  have hr : M.At (w τ.η) (fun z => z.1.2.2.2.2) :=
    fun _ _ r => r.1.2.2.2.2 rfl
  have g := (tp_wire _ _ _).pull hl
  rw [endpoints, one_mul] at g
  rw [τ.value_eq, Test.queryCost, Cap.width_triangle, triangle, Cap.width_triangle, add_mul]
  refine (g.mul (((tp_triple _ _ _ _).pull hk).mul (Cap.tp_zero_sum hp hq hr))).contract.congr ?_
  rintro ⟨⟨j,k⟩, ⟨x,y⟩, p,q,r⟩
  rw [Finset.sum_eq_single x]
  · simp [wire, triple, Test.Y, add_assoc, neg_add_eq_zero, ← ite_and]
    exact if_congr (by tauto) rfl rfl
  · intro z _ hz
    simp [triple, hz]
  · simp

lemma Test.upper (τ : Test) : FTP τ.sites τ.Y τ.value :=
  flatTest_iff.mpr fun _ hv => hv.good.tp τ.upper_tp

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
