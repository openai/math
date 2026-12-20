module
public import OAI.NumberTheory.RankCircuits.LT.Base.Scale
public import OAI.NumberTheory.RankCircuits.LT.Base.Boxes

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

namespace B

lemma mass_one : (1 : B K r).mass = 1 := by simp [mass]
lemma mass_mul (x y : B K r) : (x*y).mass = x.mass * y.mass := by
  simp [mass, Finset.prod_mul_distrib]

lemma mass_nonneg (x : B K r) : 0 ≤ x.mass := by
  rw [mass_norm]; exact norm_nonneg _

lemma mass_algebraMap (x : Ground r) :
    (algebraMap _ (B K r) x).mass = ‖x‖ ^ Module.finrank ℚ K := by
  simp [mass, Emb.card]

lemma mass_le_one {x : B K (some p)} (hx : x ∈ int K (some p)) : x.mass ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_le_iff.mp (mem_int.mp hx) _)

lemma mass_intU {x : (B K (some p))ˣ} (hx : x ∈ intU K (some p)) :
    x.val.mass = 1 := by
  rw [mass_spots]
  refine Finset.prod_eq_one fun v _ => ?_
  have e : ‖v.read x.val‖ = 1 := Spot.intU_iff.mp (intU_iff.mp hx v)
  simp [Spot.mass, e]

end B

namespace Ade

lemma mass_late (x : (Ade K)ˣ) : ∀ᶠ r in cofinite, (x.val r).mass = 1 :=
  cofinite_row.mpr ((cofinite_row.mp (lateU x)).mono fun _ h => B.mass_intU h)

lemma mass_head (x : (Ade K)ˣ) :
    ∀ᶠ s : Finset Row in atTop, mass x = ∏ r ∈ s, (x.val r).mass := by
  have h := eventually_cofinite.mp (mass_late x)
  filter_upwards [eventually_ge_atTop h.toFinset] with s hs
  exact finprod_eq_prod_of_mulSupport_subset _ (fun _ hr => hs (h.mem_toFinset.mpr hr))

lemma mass_mul (x y : (Ade K)ˣ) : mass (x*y) = mass x * mass y := by
  simp only [mass, Units.val_mul, mul_apply, B.mass_mul]
  exact finprod_mul_distrib (mass_late x) (mass_late y)

@[simp] lemma mass_one : mass (1 : (Ade K)ˣ) = 1 := by simp [mass, B.mass_one]

lemma mass_pos (x : (Ade K)ˣ) : 0 < mass x := by
  obtain ⟨s,e⟩ := (mass_head x).exists
  rw [e]
  exact Finset.prod_pos fun r _ => B.mass_pos (getU r x).isUnit

@[simp] lemma mass_inv (x : (Ade K)ˣ) : mass x⁻¹ = (mass x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mass_mul]; simp)

lemma mass_div (x y : (Ade K)ˣ) : mass (x / y) = mass x / mass y := by
  simp [div_eq_mul_inv, mass_mul]

lemma mass_post (x : (B K r)ˣ) : mass (postU r x) = x.val.mass := by
  simp only [mass, postU, Units.coe_map]
  rw [finprod_eq_single _ r (fun _ h => by rw [post_apply_of_ne h, B.mass_one]), post_apply]

lemma mass_spot (v : Spot K r) (x : v.Fˣ) : mass (v.place.postU x) = v.mass x.val :=
  (mass_post (v.postU x)).trans (B.mass_post v _)

lemma mass_near_one :
    ∀ᶠ x in 𝓝 (1 : (Ade K)ˣ), mass x = (x.val none).mass := by
  have h : ∀ᶠ x in 𝓝 (1 : (Ade K)ˣ), ∀ r, getU r x ∈ B.intU K r :=
    ripU.box_mem (fun r => B.intU_open.mem_nhds (by simp)) (Eventually.of_forall fun _ => le_rfl)
  exact h.mono fun _ hx => finprod_eq_single _ _ (by
    rintro (_|p) h
    · contradiction
    exact B.mass_intU (hx _))

@[fun_prop] lemma continuous_mass : Continuous (mass (K:=K)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : Tendsto (fun y => y / x) (𝓝 x) (𝓝 1) := by simpa using (continuous_id.div_const x).tendsto x
  have g : Continuous (fun y => ((y / x).val none).mass * mass x) := by fun_prop
  have l := g.tendsto x
  simp only [div_self', Units.val_one, one_apply, B.mass_one, one_mul] at l
  refine l.congr' ((h.eventually mass_near_one).mono fun y e => ?_)
  rw [← e, ← mass_mul, div_mul_cancel]

lemma mass_places (x : (Ade K)ˣ) :
    mass x = ∏ᶠ v : Place K, v.spot.mass (v.read x.val) := by
  have hp : ∀ᶠ r in cofinite, ∀ v : Spot K r, v.mass (v.place.read x.val) = 1 :=
    cofinite_row.mpr ((cofinite_row.mp (lateU x)).mono fun p h v => by
      have he : ‖v.place.read x.val‖ = 1 := Spot.intU_iff.mp (B.intU_iff.mp h v)
      simp [Spot.mass, he])
  have hc := eventually_cofinite.mp hp
  obtain ⟨s,e,hs⟩ := ((mass_head x).and (eventually_ge_atTop hc.toFinset)).exists
  let t := s.sigma (fun r => Finset.univ (α:=Spot K r))
  let f (y : Σ r, Spot K r) := y.2.place
  have inj : Function.Injective f := Function.LeftInverse.injective
    (g:=fun v => ⟨v.row,v.spot⟩) (fun _ => rfl)
  rw [e, finprod_eq_prod_of_mulSupport_subset _ (s:=t.image f), Finset.prod_image inj.injOn]
  · rw [Finset.prod_sigma]
    exact Finset.prod_congr rfl fun _ _ => B.mass_spots _
  · intro v hv
    have : v.row ∈ s := hs (hc.mem_toFinset.mpr fun h => hv (h v.spot))
    exact Finset.mem_image.mpr ⟨⟨v.row,v.spot⟩, Finset.mem_sigma.mpr ⟨this,Finset.mem_univ _⟩,rfl⟩

private lemma prime_pf (p : Nat.Primes) :
    ∀ᶠ s : Finset Row in atTop, ∏ r ∈ s, ‖(p.val : Ground r)‖ = 1 := by
  filter_upwards [eventually_finset_mem_atTop none, eventually_finset_mem_atTop (some p)]
    with s ha hb
  rw [← Finset.mul_prod_erase _ _ ha,
    Finset.prod_eq_single_of_mem (some p) (Finset.mem_erase.mpr ⟨by simp,hb⟩)]
  · change ‖(p.val : ℝ)‖ * ‖(p.val : ℚ_[p])‖ = 1
    rw [Real.norm_natCast, Padic.norm_p, mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr p.prop.ne_zero
  · rintro (_|q) h e
    · simp at h
    exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.prop p.prop).mpr
      (fun h => e (congrArg some (Subtype.ext h))))

private lemma nat_pf {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ s : Finset Row in atTop, ∏ r ∈ s, ‖(n : Ground r)‖ = 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p hp => exact prime_pf ⟨p,hp⟩
  | mul a b ih jh =>
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    filter_upwards [ih ha,jh hb] with _ hi hj
    simp [Finset.prod_mul_distrib, hi, hj]

private lemma int_pf {n : ℤ} (hn : n ≠ 0) :
    ∀ᶠ s : Finset Row in atTop, ∏ r ∈ s, ‖(n : Ground r)‖ = 1 := by
  cases n with
  | ofNat n => simpa using nat_pf (n:=n) (by simpa using hn)
  | negSucc n => simpa [-neg_add_rev] using nat_pf (Nat.succ_ne_zero n)

lemma rational_pf {q : ℚ} (hq : q ≠ 0) :
    ∀ᶠ s : Finset Row in atTop, ∏ r ∈ s, ‖(q : Ground r)‖ = 1 := by
  filter_upwards [int_pf (mt Rat.num_eq_zero.mp hq),nat_pf q.den_ne_zero] with _ hi hj
  simp [Rat.cast_def, Finset.prod_div_distrib, hi, hj]

lemma mass_diag (x : Kˣ) : mass (diagU x) = 1 := by
  have h := rational_pf (Algebra.norm_ne_zero_iff.mpr x.ne_zero)
  obtain ⟨s,e,hs⟩ := ((mass_head (diagU x)).and h).exists
  rw [e]
  simpa [diagU, B.mass_diag]

variable (K)

@[simp] lemma dial_zero : dial K 0 = 1 := by
  simp [dial]

lemma dial_add (s t : ℝ) : dial K (s + t) = dial K s * dial K t := by
  rw [dial, dial, dial, ← map_mul, ← map_mul]
  congr 2
  exact Units.ext (by simp [Real.exp_add])

lemma mass_dial (t : ℝ) :
    mass (dial K t) = Real.exp t ^ Module.finrank ℚ K := by
  rw [dial, mass_post]
  exact (B.mass_algebraMap _).trans (by simp)

@[fun_prop] lemma continuous_dial : Continuous (dial K) := by
  unfold dial
  apply (continuous_postU _).comp
  apply (Units.continuous_map (continuous_algebraMap ℝ (B K none))).comp
  exact Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr Real.continuous_exp

variable {K}

lemma mass_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : Ade K), ∀ u : (Ade K)ˣ, u.val = x → mass u < ε := by
  have h : ∀ᶠ x in 𝓝 (0 : Ade K), ∀ r, x r ∈ B.int K r :=
    rip.box_mem (fun r => B.int_open.mem_nhds (by simp)) (Eventually.of_forall fun _ => le_rfl)
  have ha : ∀ᶠ x in 𝓝 (0 : Ade K), (x none).mass < ε :=
    (B.continuous_mass.comp (continuous_ap none)).continuousAt.eventually
      (gt_mem_nhds (by simp [B.mass]; exact hε))
  filter_upwards [h,ha]
  rintro _ h ha u rfl
  obtain ⟨s,e,hs⟩ := ((mass_head u).and (eventually_finset_mem_atTop none)).exists
  rw [e, ← Finset.mul_prod_erase _ _ hs]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (B.mass_nonneg _) ?_) ha
  apply Finset.prod_le_one₀ (fun _ _ => B.mass_nonneg _)
  rintro (_|p) he
  · simp at he
  · exact B.mass_le_one (h _)

lemma isolated (K : Type) [Field K] [NumberField K] :
    ∀ᶠ x in 𝓝 (0 : Ade K), ∀ a : K, diag a = x → a = 0 := by
  filter_upwards [mass_small (K:=K) one_pos]
  rintro _ h a rfl
  by_contra ha
  have := h (diagU (Units.mk0 a ha)) rfl
  rw [mass_diag] at this
  exact lt_irrefl _ this

lemma finite_diag {s : Set (Ade K)} (hs : IsCompact s) : (diag ⁻¹' s).Finite := by
  refine hs.induction_on (p:=fun s => (diag ⁻¹' s).Finite) (by simp)
    (fun _ _ h h' => h'.subset (Set.preimage_mono h)) (fun _ _ h h' => h.union h') ?_
  intro x _
  have h := ((continuous_fst.sub continuous_snd).tendsto (x,x))
  simp only [nhds_prod_eq, Pi.sub_apply, sub_self] at h
  obtain ⟨t,ht,ht'⟩ := mem_prod_same_iff.mp (h (isolated K))
  refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, Set.Subsingleton.finite fun a ha b hb => ?_⟩
  exact sub_eq_zero.mp (ht' (a:=(diag a,diag b)) ⟨ha,hb⟩ _ (map_sub ..))

lemma finite_diagU {s : Set (Ade K)ˣ} (hs : IsCompact s) : (diagU ⁻¹' s).Finite :=
  ((finite_diag (hs.image Units.continuous_val)).preimage Units.val_injective.injOn).subset
    (fun _ h => ⟨_, h, rfl⟩)
