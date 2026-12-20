module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Gauss
public import OAI.NumberTheory.RankCircuits.XL.Seed.Post

import OAI.NumberTheory.RankCircuits.XL.North.Spot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North NumberField
open North.Neck
open scoped nonZeroDivisors

/-! Tame different, by looking at the different shifted by (p)
modulo p. -/

variable {K : Type} [Field K] [NumberField K]
variable (p : Nat.Primes)

lemma dual_trace (y : K) : y ∈ D.lat (-different K) ↔
    ∀ x : 𝓞 K, ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K (y*x) := by
  unfold D.lat
  rw [different,neg_neg,D.fi_fac]
  refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
    (I := (1 : FractionalIdeal (𝓞 K)⁰ K)) (by exact (1 : FI K).ne_zero)).trans ?_
  simp [FractionalIdeal.mem_one_iff,Algebra.traceForm_apply]

lemma spot_trace (y : 𝓞 K) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K y ∧ (n : kL p) = ∑ a, spot p a y := by
  obtain ⟨n,h⟩ := trace_int (x := (y : K))
    ((D.lat_le.mpr (neg_nonpos.mpr different_nn)) (lat_zero.mpr ⟨y,rfl⟩))
  let f (a) := OL.mk _ (bound_here p a y)
  have qb : (n : QB) = ∑ a : Emb K, a y := by
    rw [← map_intCast (algebraMap ℚ QB), h, trace_eq_sum_embeddings]
    exact (Fintype.sum_equiv Emb.alg _ _ (fun _ ↦ rfl)).symm
  have e : (n : OL p) = ∑ a, f a := by
    refine OL.coe_injective ?_
    rw [map_intCast,map_sum, ← map_intCast (via p), qb,map_sum]
    simp only [f, OL.coe_mk]; rfl
  exact ⟨n,h,by rw [← map_intCast (red p),e,map_sum]; simp only [spot_eq, f, small_of_bound _ (bound_here p _ y)]⟩

private lemma dual_spot (y : 𝓞 K) :
    (y : K)/p ∈ D.lat (-different K) ↔
      ∀ x : 𝓞 K, (∑ a, spot p a y * spot p a x) = 0 := by
  rw [dual_trace]
  refine forall_congr' fun x ↦ ?_
  obtain ⟨n,h,k⟩ := spot_trace p (y*x)
  simp_rw [← map_mul]
  rw [← k,CharP.intCast_eq_zero_iff _ (p : ℕ)]
  rw [show (y : K)/p * x = (p:ℚ)⁻¹ • ((y*x : 𝓞 K) : K) by
      rw [Algebra.smul_def,map_inv₀,map_natCast]; push_cast; ring,
    map_smul, ← h, smul_eq_mul, inv_mul_eq_div]
  simp_rw [eq_div_iff (Nat.cast_ne_zero.mpr p.prop.ne_zero : (p:ℚ) ≠ 0)]
  norm_cast
  simp [dvd_def, eq_comm, mul_comm]

private lemma spot_weight (y : 𝓞 K) (h : ∀ x, (∑ b, spot p b y * spot p b x) = 0)
    (a : Emb K) :
    (Finset.univ.filter (fun b ↦ spot p b = spot p a)).card * spot p a y = 0 := by
  have ind : LinearIndependent (kL p) (fun f : 𝓞 K →+* kL p ↦ ⇑f) :=
    (linearIndependent_monoidHom ..).comp RingHom.toMonoidHom
      (fun _ _ e ↦ DFunLike.ext _ _ (by have v := DFunLike.congr_fun e; exact v))
  apply linearIndependent_iff'.mp ind (Finset.univ.image (spot p))
    (fun f ↦ (Finset.univ.filter (fun b ↦ spot p b = f)).card * f y) _
    (spot p a) (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    mul_assoc]
  simp only [← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_fiberwise_of_maps_to' (g := spot (K := K) p)
    (fun _ hb ↦ Finset.mem_image_of_mem _ hb) (fun f ↦ f y * f x)).trans (h x)

-- Compare the "wraps" argument in North/Spot.
private lemma spot_mult (a : Emb K) :
    (Finset.univ.filter (fun b ↦ spot p b = spot p a)).card = (post p a).e := by
  let s := {b | spot p b = spot p a}
  suffices s.ncard = (post p a).e by
    simpa [s,← Set.ncard_coe_finset] using this
  refine le_antisymm ?_ ?_
  · obtain ⟨g,hg⟩ := exists_froben p
    let t := {b | post p b = post p a}
    let f : s × Fin (post p a).f → t := fun (b,i) ↦
      ⟨loc p (g^i.val) • b.val,by
        have e : spot p b.val = spot p a := b.prop
        rw [Set.mem_ofPred_eq,post_loc]
        apply IsDedekindDomain.HeightOneSpectrum.ext
        rw [post,post,label_ideal,label_ideal,e]⟩
    have read' (b) (i) (x) : spot p (f (b,i)).val x = spot p a x ^ p.val ^ i.val := by
      change spot p (loc p _ • b.val) x = _
      rw [spot_smul,map_pow,(air_eq_drift p).mpr hg,drift_pow,
        show spot p b.val = _ from b.prop]
    have inj : Function.Injective f := by
      rintro ⟨b,i⟩ ⟨c,j⟩ e
      obtain rfl : i = j := Fin.ext (spot_exponent p a i.isLt j.isLt
        (fun x ↦ by rw [← read' b, ← read' c,e]))
      have v := congrArg Subtype.val e
      dsimp only [f] at v
      exact Prod.ext (Subtype.ext (smul_left_cancel _ v)) rfl
    have le := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
      (post_spec p).count _ (post_p p a)] at le
    exact Nat.le_of_mul_le_mul_right le (post p a).f_pos
  · rw [← (post_spec p).inertia_count a]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨g,hg,rfl⟩
    change spot p _ = _
    exact DFunLike.ext _ _ (fun _ ↦ by rw [spot_smul,(air_eq_one p).mpr hg]; rfl)

lemma post_order (a : Emb K) : divisor (p:K) (post p a) = (post p a).e := by
  simpa [V.ord] using ord_p (post p a)

lemma spot_zero_iff (b : Emb K) {y : 𝓞 K} (hy : (y : K) ≠ 0) :
    spot p b y = 0 ↔ 0 < divisor (y:K) (post p b) := by
  rw [← RingHom.mem_ker, ← label_ideal,V.mem_iff _ hy]
  rfl

private lemma limit (a : Emb K) (tame : ¬ p.val ∣ (post p a).e) (i : ℤ) (hi : 0 ≤ i) :
    -(different K (post p a)) ≤ i - (post p a).e ↔ 0 < i := by
  obtain ⟨x,l,w⟩ := hit ((divisor (p:K)).update (post p a) i) {post p a}
  have here : divisor (x:K) (post p a) = i := by simpa using w _ (Finset.mem_singleton_self _)
  have away (v) (h : v ≠ post p a) : divisor (p:K) v ≤ divisor (x:K) v := by
    simpa [Finsupp.update_apply,h] using l v
  have nn : 0 ≤ divisor (x:K) := by
    intro v
    change (0:ℤ) ≤ _
    rcases eq_or_ne v (post p a) with rfl|ne
    · rwa [here]
    · refine le_trans ?_ (away v ne)
      simpa using divisor_int (p:𝓞 K) v
  obtain ⟨y,e⟩ := lat_zero.mp ((lat_iff x.ne_zero).mpr nn)
  have nz : (y : K) ≠ 0 := e.symm ▸ x.ne_zero
  have pn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have iff := dual_spot p y
  rw [lat_iff (div_ne_zero nz pn),divisor_div nz pn,e] at iff
  constructor
  · intro h
    have v := spot_weight p y (iff.mp (by
      intro v
      rw [Finsupp.neg_apply,Finsupp.sub_apply]
      rcases eq_or_ne v (post p a) with rfl|ne
      · rwa [post_order,here]
      · exact (neg_nonpos.mpr (different_nn v)).trans (sub_nonneg.mpr (away v ne)))) a
    rw [spot_mult,mul_eq_zero,CharP.cast_eq_zero_iff _ p.val,spot_zero_iff p a nz,e,here] at v
    exact v.resolve_left tame
  · intro pos
    have h := iff.mpr (fun z ↦ Finset.sum_eq_zero fun b _ ↦ by
      have z : spot p b y = 0 := by
        rw [spot_zero_iff p b nz,e]
        rcases eq_or_ne (post p b) (post p a) with eq|ne
        · rwa [eq,here]
        exact lt_of_lt_of_le (by rw [post_order]; exact_mod_cast (post p b).e_pos)
          (away _ ne)
      rw [z,zero_mul]) (post p a)
    rwa [Finsupp.neg_apply,Finsupp.sub_apply,here,post_order] at h

lemma different_tame (v : V K) (tame : ¬ v.p.val ∣ v.e) :
    different K v = (v.e : ℤ) - 1 := by
  obtain ⟨a,h⟩ := send (v := v) rfl
  have t := limit v.p a (by rwa [h])
  rw [h] at t
  have := t 0 le_rfl
  have := t 1 zero_le_one
  omega

lemma norm_order (I : D K) :
    padicValRat p I.norm = ∑ v ∈ above K p, I v * (v.f : ℤ) := by
  induction I using D.induction with
  | zero => simp
  | add I J i j =>
    rw [D.norm_add,padicValRat.mul I.norm_pos.ne' J.norm_pos.ne',i,j]
    simp [add_mul,Finset.sum_add_distrib]
  | neg I i =>
    rw [D.norm_neg,padicValRat.inv,i]
    simp
  | atom v =>
    rw [D.norm_atom,v.q_eq,Nat.cast_pow,padicValRat.pow]
    rcases eq_or_ne v.p p with h|h
    · rw [h,padicValRat.self p.prop.one_lt]
      simp [V.atom_apply,h]
    · have nd : ¬ p.val ∣ v.p.val :=
        fun d ↦ h (Subtype.ext ((Nat.dvd_prime v.p.prop).mp d |>.resolve_left p.prop.ne_one).symm)
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd]
      simp [V.atom_apply,h]
