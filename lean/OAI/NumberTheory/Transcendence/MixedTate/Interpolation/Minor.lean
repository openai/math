module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Prune

/-!
# Minor-arc key lemma for sampling

For a sum equation with pinned slots and b free slots, folding
the former into the coefficients, write Dᵢ for the three resulting
coefficients. The Fourier summand is the product of the three free
block transforms evaluated along pullbacks of the frequency via
the Dᵢ.

We show that if the total absolute sum on a set of frequencies
is significant, then there must be a significant summand there,
and its frequency will be very close to a low rational. Here
the frequencies are taken in the mesh we'll eventually use for
counting, i.e., with resolution slightly coarser than 1/X^{h+b}.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]

/-! ## Pins -/

/-- The coefficients after h slots are pinned. -/
structure Pins (p : Fam Palette) (h : ℕ) (c : Row → 𝓞 F)
    (D : Fam (Row → 𝓞 F)) : Prop where
  admissible : Admissible c
  origin (i : Row) :
    ∃ x : Fam (𝓞 F), Ev (Allowed p i x ∧ D i = c i * x)
  balanced (i : Row) : Balanced (D i) (↑X^h)

variable {p : Fam Palette} {h b : ℕ} {c : Row → 𝓞 F}
    {D : Fam (Row → 𝓞 F)} {i j k : Row}

theorem Pins.cop (hD : Pins p h c D) (hij : i ≠ j) :
    Ev (IsCoprime (D i) (D j)) := by
  obtain ⟨x,hx⟩ := hD.origin i
  obtain ⟨y,hy⟩ := hD.origin j
  have hm (i) : Ev (Nm (c i) ≤ Z) := (largeZ.ge _).mono fun _ => Nat.cast_le.mp
  filter_upwards [hx,hy,hm i,hm j] with n hx hy hi hj
  rw [hx.2,hy.2]
  exact .mul_left
    ((hD.admissible.cop hij).mul_right (hy.1.rough.cop_of_small (hD.admissible.ne _) hi).symm)
    ((hx.1.rough.cop_of_small (hD.admissible.ne _) hj).mul_right (Allowed.cop hij hx.1 hy.1))

theorem Pins.ram (hD : Pins p h c D) {r : Fam (Freq F)} (hr : Low r) (i : Row) :
    Ev (ram (pull (D i) r) = ram (pull (c i) r)) := by
  obtain ⟨x,hx⟩ := hD.origin i
  have e := (hr.pull_low (c i)).ram_rough (hx.mono fun _ hi => hi.1.rough)
  filter_upwards [hx,e] with n hx e
  rw [hx.2, mul_comm,pull_mul,e]

theorem Pins.norm (hD : Pins p h c D) (i : Row) :
    ↑(Nm (D i)) ≪[base] ↑X ^ (h * dim F) := by
  simpa only [pow_mul] using (hD.balanced i).norm_bound

theorem Pins.norm_pos (hD : Pins p h c D) (i : Row) :
    Ev (0 < Nm (D i)) := (hD.balanced i).ne.mono fun _ => Nm_pos

/-! ## Scales -/

theorem tagDen_cast [Step] (h : ℕ) :
    (tagDen F h : ℝ) = ((X:ℝ)^(h * dim F))^2 * X := by
  rw [tagDen,Nat.cast_pow,tagExp,pow_succ,mul_comm 2,pow_mul]

theorem lower_Xpow (d : ℕ) : 1 ≪[base] ↑X ^ d := by
  simpa using (show 1 ≪[base] ↑X by price [largeX]).pow d

theorem saving_Xpow {a b : ℕ} (hab : a < b) :
    ↑X ^ a ≪≪[modest] ↑X ^ b := by
  price [hugeX] scale [(show (a:ℝ) < b by exact_mod_cast hab)]

theorem Pins.two_norms (hD : Pins p h c D) (j k : Row) :
    ↑(Nm (D j * D k)) ≪≪[modest] ↑(tagDen F h) := by
  simp only [map_mul,Nat.cast_mul,tagDen_cast]
  price [hD.norm j,hD.norm k,hugeX]

theorem Pins.norm_low (hD : Pins p h c D) (i : Row) {θ : Fam (Freq F)} (hθ : Low θ) :
    ↑(Nm (D i) * addOrderOf θ) ≪≪[modest] ↑(tagDen F h) := by
  simp only [Nat.cast_mul,tagDen_cast]
  price [hD.norm i,hθ.order,hugeX,lower_Xpow (h * dim F)]

theorem Long.bound (hl : Long F h b) : 3 ≤ b := by
  unfold Long tagExp at hl; omega

theorem Long.pos (hl : Long F h b) : 0 < b :=
  Nat.lt_of_lt_of_le (by decide) hl.bound

theorem Long.room (hl : Long F h b) :
    ↑(tagDen F h)^2 ≪≪[modest] ↑X ^ b := by
  simp only [tagDen,Nat.cast_pow, ← pow_mul]
  exact saving_Xpow hl

theorem Long.room' (hl : Long F h b) :
    ↑X^2 ≪≪[modest] ↑X ^ (h+b) :=
  saving_Xpow (by have := hl.bound; omega)

theorem Long.identify (hl : Long F h b) {ξ r : Fam (Freq F)}
    (hr : Ev (r ∈ rationals F (tagDen F h)))
    (he : ‖ξ-r‖ ≪[modest] (↑X^b)⁻¹) :
    Ev (nearest (tagDen F h) ξ = r) :=
  nearest_ev hr (by price [he,hl.room])

/-- Counting grid not too fine. -/
structure Coarse (m : Fam ℕ) (L : ℕ) : Prop where
  pos : Ev (0 < m)
  saving : ↑m ≪≪[base] ↑X ^ L

variable {m : Fam ℕ}

theorem Coarse.sep {L : ℕ} (hc : Coarse m L) {ξ η : Fam (Freq F)}
    (hξ : Ev (ξ ∈ mesh F m)) (hη : Ev (η ∈ mesh F m))
    (he : ‖ξ-η‖ ≪[base] (↑X^L)⁻¹) :
    Ev (ξ = η) := by
  have hs : Ev (↑m * ‖ξ-η‖ ≤ 1/2) := by price [he,hc.saving]
  filter_upwards [hξ,hη,hs,hc.pos] with n hξ hη hs hp
  refine sub_eq_zero.mp (mesh_separate hp ?_ hs)
  rw [smul_sub,(mem_mesh hp).mp hξ,(mem_mesh hp).mp hη, sub_self]

/-! ## Cluster tags

The three projections map ξ to the tile of the pullback by Dᵢ.
Fix distinct i,j,k, and form a cluster as in the trilinear
lemma: pairs (ξ,η) with same projection at j and prescribed
projection of η at k.

The key will be that the i-tiles of the ξ in this cluster
are well-coded relative to an anchor in the cluster. Subtract
the i-tile of the anchor ξ₀; we'll be close to a rational,
built out of the j and k kernels by pullback at i. By
coprimality this construction is unambiguous, and we can
recover the whole pair (ξ,η) from the rational.

Thus, tags relative to the anchor are injective on
the cluster. Meanwhile their order divides Nm(DⱼDₖ).
-/

structure Split (a b : 𝓞 F) (r s : Freq F) : Prop where
  left : pull a (r-s) = 0
  right : pull b s = 0

namespace Split
variable {a b d : 𝓞 F} {r s r' s' : Freq F}

theorem ker (h : Split a b r s) : pull (a*b) r = 0 := by
  rw [← sub_add_cancel r s,map_add,pull_mul,pull_comm,h.left,
    pull_mul,h.right,map_zero,map_zero,zero_add]

theorem kill (h : Split a b r s) (d : 𝓞 F) :
    Nm (a*b) • pull d r = 0 := by
  rw [← map_nsmul,kernel_Nm h.ker,map_zero]

theorem uniq (ha : IsCoprime d a) (hb : IsCoprime d b) (hab : IsCoprime a b)
    (h : Split a b r s) (h' : Split a b r' s')
    (he : pull d r = pull d r') : r = r' ∧ s = s' := by
  have e : r = r' := sub_eq_zero.mp (kernel_zero (ha.mul_right hb)
    (by rw [map_sub,he,sub_self]) (by rw [map_sub,h.ker,h'.ker,sub_self]))
  refine ⟨e, sub_eq_zero.mp (kernel_zero hab ?_ (by rw [map_sub,h.right,h'.right,sub_self]))⟩
  rw [show s-s' = (r'-s') - (r-s) by rw [e]; abel,map_sub,h.left,h'.left,sub_self]

end Split

def projection [Step] (D : Row → 𝓞 F) (b : ℕ) (i : Row) (ξ : Freq F) :=
  tile b (pull (D i) ξ)

def groupPairs [Step] (m : ℕ) (D : Row → 𝓞 F) (b : ℕ) (j k : Row) :=
  Energy.cluster (mesh F m) (projection D b j) (projection D b k)

def codeTag [Step] (D : Row → 𝓞 F) (h b : ℕ) (i : Row)
    (z u : Freq F × Freq F) :=
  tag h (projection D b i z.1) (projection D b i u.1)

theorem price_fsub {ξ η : Fam (Freq F)} {r : Fam ℝ}
    (hx : ‖ξ‖ ≪[base] r) (hy : ‖η‖ ≪[base] r) :
    ‖ξ-η‖ ≪[base] r :=
  Price.trans (.of_norm_le (always (norm_sub_le ..))) (hx.add hy)

namespace Pins
variable [IsTotallyComplex F]

theorem lift_zero (hD : Pins p h c D) {ξ : Fam (Freq F)}
    (hξ : ‖pull (D i) ξ‖ ≪[base] (↑X^b)⁻¹) :
    ∃ r : Fam (Freq F), Ev (pull (D i) r = 0) ∧
      ‖ξ-r‖ ≪[base] (↑X^(h+b))⁻¹ := by
  obtain ⟨r,hr,he⟩ := (hD.balanced i).approx_kernel ξ
  refine ⟨r,hr,?_⟩
  simp only [pow_add]; price [he,hξ,largeX]

theorem projection_approx (hD : Pins p h c D) (i : Row) {ξ η r : Fam (Freq F)}
    (he : ‖ξ-η-r‖ ≪[base] (↑X^(h+b))⁻¹) :
    ‖projection D b i ξ - projection D b i η - pull (D i) r‖ ≪[base] (↑X^b)⁻¹ := by
  have hp : ‖pull (D i) (ξ-η-r)‖ ≪[base] (↑X^b)⁻¹ :=
    (price_pull _ _).trans (by
      simp only [pow_add] at he
      price [he,(hD.balanced i).im_bound])
  refine (price_fsub hp (price_fsub (tile_error b (pull (D i) ξ))
    (tile_error b (pull (D i) η)))).congr_left ?_
  exact always (by intro; simp only [projection,map_sub]; congr 1; abel)

variable {t : Fam (Freq F)} {z z' u : Fam (Freq F × Freq F)}

/-- The code tag has a kernel splitting, and both coordinates
of a pair can be recovered approximately. -/
theorem decompose (hD : Pins p h c D) (hl : Long F h b) (i : Row)
    (hz : Ev (z ∈ groupPairs m D b j k t)) (hu : Ev (u ∈ groupPairs m D b j k t)) :
    ∃ r s : Fam (Freq F), Ev (Split (D j) (D k) r s) ∧
      Ev (codeTag D h b i z u = pull (D i) r) ∧
      (‖z.1-u.1-r‖ ≪[base] (↑X^(h+b))⁻¹) ∧
      (‖z.2-u.2-s‖ ≪[base] (↑X^(h+b))⁻¹) := by
  simp only [groupPairs,Energy.mem_cluster,projection,ev_and] at hz hu
  have hj : ‖pull (D j) ((z.1-z.2) - (u.1-u.2))‖ ≪[base] (↑X^b)⁻¹ := by
    simp only [map_sub]
    exact price_fsub (tile_close hz.2.2.1) (tile_close hu.2.2.1)
  have hk : ‖pull (D k) (z.2-u.2)‖ ≪[base] (↑X^b)⁻¹ := by
    simp only [map_sub]
    exact tile_close ((hz.2.2.2.and hu.2.2.2).mono fun _ hi => hi.1.trans hi.2.symm)
  obtain ⟨d,hd,hde⟩ := hD.lift_zero hj
  obtain ⟨s,hs,hse⟩ := hD.lift_zero hk
  have hre : ‖z.1-u.1-(d+s)‖ ≪[base] (↑X^(h+b))⁻¹ :=
    (hde.norm_add hse).congr_left (always (by intro; congr 1; abel))
  have hsp : Ev (Split (D j) (D k) (d+s) s) :=
    (hd.and hs).mono fun _ hi => ⟨by simpa using hi.1,hi.2⟩
  refine ⟨_,_,hsp,hl.identify ?_ (hD.projection_approx i hre).of_base,hre,hse⟩
  filter_upwards [hsp, hD.norm_pos j, hD.norm_pos k,
    le_of_saving (hD.two_norms j k)] with n hsp hj hk hn
  exact mem_rationals_of_killed (by rw [map_mul]; exact mul_pos hj hk) hn (hsp.kill _)

theorem code_dvd (hD : Pins p h c D) (hl : Long F h b) (i : Row)
    (hz : Ev (z ∈ groupPairs m D b j k t)) (hu : Ev (u ∈ groupPairs m D b j k t)) :
    Ev (addOrderOf (codeTag D h b i z u) ∣ Nm (D j * D k)) := by
  obtain ⟨_,_,hsp,ht,-⟩ := hD.decompose hl i hz hu
  filter_upwards [hsp,ht] with n hsp ht
  rw [ht]
  exact addOrderOf_dvd_of_nsmul_eq_zero (hsp.kill _)

theorem code_inj (hD : Pins p h c D) (hl : Long F h b) (hc : Coarse m (h+b))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : Ev (u ∈ groupPairs m D b j k t))
    (hz : Ev (z ∈ groupPairs m D b j k t))
    (hz' : Ev (z' ∈ groupPairs m D b j k t))
    (e : Ev (codeTag D h b i z u = codeTag D h b i z' u)) :
    Ev (z = z') := by
  obtain ⟨r,s,hsp,ht,h₁,h₂⟩ := hD.decompose hl i hz hu
  obtain ⟨r',s',hsp',ht',h₁',h₂'⟩ := hD.decompose hl i hz' hu
  have he : Ev (r = r' ∧ s = s') := by
    filter_upwards [hD.cop hij,hD.cop hik,hD.cop hjk,hsp,hsp',ht,ht',e]
      with n hij hik hjk hsp hsp' ht ht' e
    exact Split.uniq hij hik hjk hsp hsp' (ht.symm.trans (e.trans ht'))
  simp only [groupPairs,Energy.mem_cluster,ev_and] at hz hz'
  have hξ : Ev (z.1 = z'.1) :=
    hc.sep hz.1 hz'.1 ((price_fsub h₁ h₁').congr_left
      (he.mono fun _ hi => by simp [hi.1]))
  have hη : Ev (z.2 = z'.2) :=
    hc.sep hz.2.1 hz'.2.1 ((price_fsub h₂ h₂').congr_left
      (he.mono fun _ hi => by simp [hi.2]))
  exact (hξ.and hη).mono fun _ hi => Prod.ext hi.1 hi.2

/-- Uniform version. -/
theorem code_property (hD : Pins p h c D) (hl : Long F h b) (hc : Coarse m (h+b))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Fam (Freq F)) :
    Ev (∀ u ∈ groupPairs m D b j k t,
      (∀ z ∈ groupPairs m D b j k t, addOrderOf (codeTag D h b i z u) ∣ Nm (D j * D k)) ∧
      Set.InjOn (fun z => codeTag D h b i z u) (groupPairs m D b j k t)) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_and.mpr
    ⟨ev_forall.mpr (fun z => ev_imp.mpr fun hz => hD.code_dvd hl i hz hu),?_⟩
  exact ev_forall.mpr fun z => ev_imp.mpr fun hz =>
    ev_forall.mpr fun z' => ev_imp.mpr fun hz' =>
    ev_imp.mpr (hD.code_inj hl hc hij hik hjk hu hz hz')

end Pins

/-! ## Thinness -/

/-- Use the primes coming from pin labels (not coefficients)
to define bad pairs. -/
theorem Pins.split_norm (hD : Pins p h c D) (j k : Row) :
    ∃ r : Fam ℕ,
      Ev (0 < r ∧ Nm (D j * D k) = Nm (c j * c k) * r) ∧
      Ev (∀ l ∈ r.primeFactors, p l ≠ none) ∧
      ↑(#(r.primeFactors)) ≪[modest] 1 := by
  obtain ⟨x,hx⟩ := hD.origin j
  obtain ⟨y,hy⟩ := hD.origin k
  let r : Fam ℕ := Nm (x*y)
  have he : Ev (0 < r ∧ Nm (D j * D k) = Nm (c j * c k) * r) := by
    filter_upwards [hx,hy] with n hx hy
    exact ⟨Nm_pos (mul_ne_zero hx.1.rough.ne hy.1.rough.ne), by
      rw [hx.2,hy.2,mul_mul_mul_comm,map_mul]⟩
  refine ⟨r,he,?_,?_⟩
  · filter_upwards [hx,hy] with n hx hy l hl
    unfold r at hl
    rw [map_mul,Nat.primeFactors_mul (Nm_pos hx.1.rough.ne).ne'
      (Nm_pos hy.1.rough.ne).ne'] at hl
    rcases mem_union.mp hl with hl|hl
    · simp [hx.1.color l hl]
    · simp [hy.1.color l hl]
  · have hd : Ev (r ≤ Nm (D j * D k)) := by
      filter_upwards [he,hD.norm_pos j,hD.norm_pos k] with n he hj hk
      exact Nat.le_of_dvd (by rw [map_mul]; exact mul_pos hj hk) (by rw [he.2]; exact dvd_mul_left ..)
    have hp : ↑r ≪[power ↑X] 1 := by
      have hb : ↑(tagDen F h) ≪[power ↑X] 1 := by
        simp only [tagDen,Nat.cast_pow]
        exact Price.pow_bound (by price [largeX]) _
      price [cast_le hd,(hD.two_norms j k).base,hb]
    exact (price_primeFactors hp).of_base.trans (modestT.pow_bound _)

/-- Good pairs with order dividing q*r have tag in the q-grid,
when we mark primes of r. -/
theorem tag_good [Step] (h b : ℕ) {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {τ σ : Freq F} (hτ : τ ∈ tiles F b) (hσ : σ ∈ tiles F b)
    (hd : addOrderOf (tag h τ σ) ∣ q*r)
    (hg : (τ, σ) ∉ flags F h b r.primeFactors) :
    tag h τ σ ∈ mesh F q := by
  have hdj : Disjoint (addOrderOf (tag h τ σ)).primeFactors r.primeFactors :=
    disjoint_left.mpr fun l hl hl' => hg
      (mem_filter.mpr ⟨mem_product.mpr ⟨hτ,hσ⟩,l,mem_inter.mpr ⟨hl',hl⟩⟩)
  have hc := (Nat.disjoint_primeFactors
    (mem_rationals.mp (tag_mem ..)).1.ne' hr.ne').mp hdj
  exact (mem_mesh hq).mpr (addOrderOf_dvd_iff_nsmul_eq_zero.mp (hc.dvd_of_dvd_mul_right hd))

variable {μ : Fam (Fleet F)}

theorem Ready.thin [IsTotallyComplex F] (hs : Ready p μ h b)
    (hD : Pins p h c D) (hc : Coarse m (h+b)) :
    Energy.Thin (mesh F m) (projection D b) (fun i => profile (μ i) b) := by
  intro i j k hij hik hjk t
  obtain ⟨r,he,ha,hr⟩ := hD.split_norm j k
  let q := Nm (c j * c k)
  have hq : 0 < q := Nm_pos (mul_ne_zero (hD.admissible.ne _) (hD.admissible.ne _))
  refine ⟨_,#(mesh F q),hs.pruned i _ ha hr,.const _,?_⟩
  filter_upwards [he,hD.code_property hs.long hc hij hik hjk t] with n he hcode
  refine ⟨fun z hz z' hz' e => (hcode z hz).2 hz hz' (by
      simp only [codeTag,e]), fun u hu => ?_⟩
  refine card_le_card_of_injOn (fun z => codeTag D h b i z u) ?_
    ((hcode u hu).2.mono (fun _ hz => (Energy.mem_neighbors.mp hz).1))
  intro z hz
  obtain ⟨hz,hg⟩ := Energy.mem_neighbors.mp hz
  exact tag_good h b hq he.1 (tile_mem ..) (tile_mem ..)
    ((hcode u hu).1 z hz |>.trans (dvd_of_eq he.2)) hg

/-! ## Significant summands -/

def tone (D : Row → 𝓞 F) (μ : Fleet F) (b : ℕ) (i : Row) (ξ : Freq F) :=
  cf (block (μ i) b) (pull (D i) ξ)

/-- Counting Fourier summand. -/
def summand (D : Row → 𝓞 F) (μ : Fleet F) (b : ℕ) (ξ : Freq F) :=
  ∏ i, tone D μ b i ξ

theorem Ready.speck [IsTotallyComplex F] (hs : Ready p μ h b)
    (hD : Pins p h c D) (hc : Coarse m (h+b))
    {s : Fam (Finset (Freq F))} (hsub : Ev (s ⊆ mesh F m))
    (hsig : 1 ≪[modest] ∑ ξ ∈ s, ‖summand D μ b ξ‖) :
    ∃ ξ : Fam (Freq F), Ev (ξ ∈ s) ∧
      ∀ i : Row, 1 ≪[modest] ‖tone D μ b i ξ‖ := by
  simp only [summand,norm_prod] at hsig
  refine ((hs.thin hD hc).sub hsub).point
    (always fun _ _ => tile_mem ..) (always fun _ _ => profile_nonneg ..)
    (fun i => (hs.slot i).energy b) ?_ hsig
  exact ev_forall_static.mpr fun i => ((hs.slot i).profile_bound b).mono fun _ hi _ => hi _

theorem Low.of_pulls {ξ : Fam (Freq F)} {x y : Fam (𝓞 F)}
    (hxy : Ev (IsCoprime x y)) (hx : Low (pull x ξ)) (hy : Low (pull y ξ)) :
    Low ξ := by
  refine Low.killed ((hx.pos.and hy.pos).mono (fun _ hi => mul_pos hi.1 hi.2)) ?_ ?_
  · filter_upwards [hxy] with n hn
    refine kernel_zero hn ?_ ?_
    · rw [map_nsmul,mul_comm,mul_smul,addOrderOf_nsmul_eq_zero,smul_zero]
    · rw [map_nsmul,mul_smul,addOrderOf_nsmul_eq_zero,smul_zero]
  · simp only [Nat.cast_mul]
    exact hx.order.mul_bound hy.order

variable [IsTotallyComplex F]

/-- A large factor identifies the nearest rational (to the tag
denominator cutoff) and shows its pullback is low. -/
theorem Ready.large_tone (hs : Ready p μ h b)
    (hD : Pins p h c D) {ξ : Fam (Freq F)}
    (hsig : 1 ≪[modest] ‖tone D μ b i ξ‖) :
    Low (pull (D i) (nearest (tagDen F h) ξ)) ∧
      ‖ξ - nearest (tagDen F h) ξ‖ ≪[modest] (↑X^(h+b))⁻¹ := by
  obtain ⟨θ,hθ,hθe⟩ := (hs.slot i).approx hs.long.bound hsig
  obtain ⟨r,he,hre⟩ := (hD.balanced i).approx_lift ξ θ
  have hr : ‖ξ-r‖ ≪[modest] (↑X^(h+b))⁻¹ := by
    simp only [pow_add]
    price [hre,hθe,largeX]
  have hmem : Ev (r ∈ rationals F (tagDen F h)) := by
    filter_upwards [he,hD.norm_pos i,hθ.pos,le_of_saving (hD.norm_low i hθ)]
      with n he hi hp hn
    refine mem_rationals_of_killed (mul_pos hi hp) hn ?_
    rw [mul_smul]
    exact kernel_Nm (by rw [map_nsmul,he,addOrderOf_nsmul_eq_zero])
  have hn : Ev (nearest (tagDen F h) ξ = r) := by
    refine hs.long.identify hmem ?_
    simp only [pow_add] at hr
    price [hr,lower_Xpow h,largeX]
  exact ⟨hθ.congr ((he.and hn).mono fun _ hi => by rw [hi.2,hi.1]),
    hr.congr_left (hn.mono fun _ hi => by rw [hi])⟩

/-- Minor-arc key lemma.

A sum on any subset of the mesh can only be significant if
there is a significant summand in it, of major type.
"Major" here means that the nearest rational (now with
denominator cutoff X) is low, with a modest offset.
-/
theorem Ready.key (hs : Ready p μ h b) (hD : Pins p h c D) (hc : Coarse m (h+b))
    {s : Fam (Finset (Freq F))} (hsub : Ev (s ⊆ mesh F m))
    (hsig : 1 ≪[modest] ∑ ξ ∈ s, ‖summand D μ b ξ‖) :
    ∃ ξ : Fam (Freq F), Ev (ξ ∈ s) ∧ (1 ≪[modest] ‖summand D μ b ξ‖) ∧
      Low (nearest X ξ) ∧ (‖offsetVec m ξ (nearest X ξ)‖ ≪[modest] 1) := by
  obtain ⟨ξ,hξ,hsig⟩ := hs.speck hD hc hsub hsig
  obtain ⟨h₀,he⟩ := hs.large_tone hD (hsig 0)
  have hr := Low.of_pulls (hD.cop (by decide : (0 : Row) ≠ 1)) h₀
    (hs.large_tone hD (hsig 1)).1
  have hn := nearest_ev (ξ:=ξ) (hr.mem hugeX) (by price [he,hs.long.room'])
  refine ⟨ξ,hξ,?_,hr.congr (hn.mono fun _ hi => hi.symm),?_⟩
  · simpa [summand,norm_prod] using Price.prod (s:=univ) (fun i _ => hsig i)
  · have he' : ‖ξ-nearest X ξ‖ ≪[modest] (↑X^(h+b))⁻¹ :=
      he.congr_left (hn.mono fun _ hi => by rw [hi])
    simp only [offsetVec,norm_smul,Real.norm_eq_abs,norm_principal]
    price [he',hc.saving]


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
