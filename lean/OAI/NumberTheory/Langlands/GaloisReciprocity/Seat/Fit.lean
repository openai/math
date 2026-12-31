module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ArcOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Translation between contact conventions

Polarizing P1's scalar self-contact, and representing ae arc conditions
pointwise (for `FitsPairs`, `Aligned`).
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter TimeGroup _root_.MeasureTheory

variable {R : Arith} {K : Sky} (S : Seat R K)
    (p : Nat.Primes) (e : S.P.Eval p)
    {j : ℤ} {F G : Profile K.G}

private lemma rate_nat (n : ℕ) (z : K.Z) :
    rate p n z.1.toAdd = logPrime p * scale z := by
  rw [rate, min_eq_left]
  · rfl
  simpa using mul_nonneg (Nat.cast_nonneg n) (logPrime_pos p).le

private lemma hop_nat (n : ℕ) (z : K.Z) :
    S.hop p n e z = z * S.m.alpha p e ^ n := by
  rw [hop, zpow_natCast]

private lemma old (F) :
    _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.contact p (S.m.h p e) F = ∑' n : ℕ+, S.contact p n e F F := by
  rw [_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.contact, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← integral_const_mul, contact]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [rate_nat, hop_nat, mul_assoc, mul_assoc, mul_assoc]
  rfl

public lemma summable_contact (F G) : Summable (fun i => S.contact p i e F G) := by
  obtain ⟨b,_,c,hc,h⟩ := exists_slab (F ⊔ G)
  have m := (le_slab hc.le).mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (2*b/logPrime p)
  rw [div_lt_iff₀ (logPrime_pos p)] at hn
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset ?_
  intro i hi
  by_contra k
  apply hi
  apply contact_zero
  refine .of_forall fun z => ?_
  by_contra! t
  have f := (m z (lt_of_lt_of_le (lt_of_le_of_ne (F.nonneg_apply z) (Ne.symm t.1)) le_sup_left)).1
  have g := (m (S.hop p i e z)
    (lt_of_lt_of_le (lt_of_le_of_ne (G.nonneg_apply _) (Ne.symm t.2)) le_sup_right)).1
  rw [hop_time] at g
  apply k
  have l : -(n:ℝ) ≤ (i:ℝ) :=
    le_of_mul_le_mul_right (by linarith only [hn,f.2,g.1]) (logPrime_pos p)
  have u : (i:ℝ) ≤ n :=
    le_of_mul_le_mul_right (by linarith only [hn,f.1,g.2]) (logPrime_pos p)
  exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩

public lemma meet_null (hd : ∀ᵐ z ∂K.κ, F z = 0 ∨ G z = 0) :
    (F ⊓ G).toFun =ᵐ[K.κ] (0 : Profile K.G) := by
  filter_upwards [hd] with z hz
  change min (F z) (G z) = 0
  rcases hz with h|h
  · rw [h, min_eq_left (G.nonneg_apply _)]
  rw [h, min_eq_right (F.nonneg_apply _)]

public lemma polarize (hd : ∀ᵐ z ∂K.κ, F z = 0 ∨ G z = 0) :
    _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.contact p (S.m.h p e) (F ⊔ G) + _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.contact p (S.m.h p e) (F ⊓ G)
      - _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.contact p (S.m.h p e) F - _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.contact p (S.m.h p e) G
    = ∑' i, S.contact p i e F G := by
  have t (F G) : Summable (fun i : ℕ+ => S.contact p i e F G) :=
    (S.summable_contact p e F G).comp_injective
      (i := fun i : ℕ+ => (i : ℤ)) (fun _ _ h => by dsimp only at h; exact_mod_cast h)
  have z : S.contact p 0 e F G = 0 := contact_zero _ _ _ _ (by simpa)
  rw [tsum_int_eq_zero_add_tsum_pnat (S.summable_contact ..), z, zero_add, old, old, old, old]
  simp_rw [contact_flip]
  rw [← (t ..).tsum_add (t ..), ← ((t ..).add (t ..)).tsum_sub (t ..),
    ← (((t ..).add (t ..)).sub (t ..)).tsum_sub (t ..), ← (t ..).tsum_add (t ..)]
  have h : (F ⊔ G).toFun =ᵐ[K.κ] (F + G).toFun := by
    filter_upwards [hd] with z hz
    change max (F z) (G z) = F z + G z
    rcases hz with h|h
    · rw [h, max_eq_right (G.nonneg_apply _), zero_add]
    rw [h, max_eq_left (F.nonneg_apply _), add_zero]
  refine tsum_congr fun n => ?_
  have i : S.contact p n e (F ⊓ G) (F ⊓ G) = 0 :=
    contact_zero _ _ _ _ ((meet_null hd).mono fun _ hz => Or.inl hz)
  rw [i, contact_congr _ _ _ _ h h, contact_add_left, contact_add_right, contact_add_right]
  abel

variable {S p e} {d : ℝ}

private lemma refine_ae (F : Profile K.G) {P : K.Z → Prop} (hp : ∀ᵐ z ∂K.κ, P z) :
    ∃ H : Profile K.G, H ≤ F ∧ H.toFun =ᵐ[K.κ] F ∧
      ∀ z, 0 < H z → P z := by
  obtain ⟨t, ht, hm, hz⟩ :=
    exists_measurable_superset_of_null (show K.κ {z | ¬P z} = 0 from hp)
  refine ⟨F.restrict hm.compl, ?_, ?_, ?_⟩
  · intro z
    rw [Profile.coe_restrict]
    by_cases k : z ∈ tᶜ
    · rw [Set.indicator_of_mem k]
    · rw [Set.indicator_of_notMem k]; exact F.nonneg _
  · have h : ∀ᵐ z ∂K.κ, z ∈ tᶜ := by
      simpa [ae_iff] using hz
    rw [Profile.coe_restrict]
    exact h.mono fun _ h => Set.indicator_of_mem h _
  · intro z pos
    by_contra k
    have u : z ∈ t := ht k
    simp [u] at pos

private lemma no_both (ha : Arc K p F) (hne : j ≠ 0) :
    ∀ᵐ z ∂K.κ, F z = 0 ∨ F (S.hop p j e z) = 0 := by
  obtain ⟨_,_,len,f⟩ := ha
  change ∀ᵐ z ∂K.κ, F z ≠ 0 → _ at f
  filter_upwards [f, S.ae_hop p j e f] with z h k
  by_contra! w
  exact hne (index_unique len (h w.1) (by simpa using k w.2))

private lemma both (h : Twin K p j F G) (t : S.Tall p j e F G d) (n : ℕ) :
    ∀ᵐ z ∂K.κ, 0 < F z → 0 < G (S.hop p n e z) →
      j.natAbs = n ∧
      (F z + G (S.hop p n e z))*rate p n z.1.toAdd ≤ d := by
  by_cases k : (n:ℤ) ≠ j
  · exact (h.off k).mono fun _ r a b => (b.ne' (r.resolve_left a.ne')).elim
  simp only [not_not, ne_eq] at k
  subst j
  unfold Tall at t
  exact t.mono fun _ r a b => ⟨by simp, r a.ne' b.ne'⟩

private lemma pos_hop (h : Twin K p j F G) (t : S.Tall p j e F G d) :
    ∀ᵐ z ∂K.κ, ∀ n : ℕ, 0 < n → 0 < (F ⊔ G) z → 0 < (F ⊔ G) (S.hop p n e z) →
      j.natAbs = n ∧
      ((F ⊔ G) z + (F ⊔ G) (S.hop p n e z))*rate p n z.1.toAdd ≤ d := by
  refine ae_all_iff.mpr fun n => ?_
  by_cases k : 0 < n
  · have hn : (n:ℤ) ≠ 0 := by omega
    filter_upwards [no_both (e := e) h.left_arc hn, no_both (e := e) h.right_arc hn,
      both h t n, both h.flip t.flip n] with z f g a b
    rw [Int.natAbs_neg] at b
    rw [Profile.sup_apply, Profile.sup_apply]
    intro _
    rcases max_choice (F z) (G z) with x|x <;>
      rcases max_choice (F (S.hop p n e z)) (G (S.hop p n e z)) with y|y <;>
      rw [x,y]
    · exact fun u v => (v.ne' (f.resolve_left u.ne')).elim
    · exact a
    · exact b
    · exact fun u v => (v.ne' (g.resolve_left u.ne')).elim
  exact .of_forall fun _ hn => (k hn).elim

public lemma tall_fits (h : Twin K p j F G) (t : S.Tall p j e F G d) :
    ∃ F' G' : Profile K.G, (F'.toFun =ᵐ[K.κ] F) ∧ (G'.toFun =ᵐ[K.κ] G) ∧
      FitsPairs p (S.m.h p e) d (F' ⊔ G') := by
  obtain ⟨H,l,m,r⟩ := refine_ae (F ⊔ G) (pos_hop h t)
  refine ⟨F ⊓ H, G ⊓ H,
    m.mono (fun _ k => min_eq_left (le_sup_left.trans_eq k.symm)),
    m.mono (fun _ k => min_eq_left (le_sup_right.trans_eq k.symm)), ?_⟩
  rw [← inf_sup_right, inf_eq_right.mpr l]
  intro z hz
  have step (n : ℕ) (pos : 0 < n)
      (hp : 0 < H (z * S.m.alpha p e ^ n)) :
      j.natAbs = n ∧
        (H z + H (z * S.m.alpha p e ^ n))*logPrime p*scale z ≤ d := by
    rw [← hop_nat] at hp ⊢
    obtain ⟨a,b⟩ := r z hz n pos (hz.trans_le (l z)) (hp.trans_le (l _))
    rw [mul_assoc, ← rate_nat p n]
    exact ⟨a,(mul_le_mul_of_nonneg_right (add_le_add (l _) (l _)) (rate_pos ..).le).trans b⟩
  intro n hn hp
  obtain ⟨a,b⟩ := step n hn hp
  refine ⟨b,fun k lt => le_antisymm (le_of_not_gt fun hk => ?_) (H.nonneg _)⟩
  exact lt.ne (a.symm.trans (step k (hn.trans lt) hk).1)

public lemma cross_aligned (h : S.Cross p j e F G d) :
    ∃ H : Profile K.G, (H.toFun =ᵐ[K.κ] F) ∧
      Aligned p (S.m.alpha p e ^ (-j)) d G H := by
  unfold Cross at h
  obtain ⟨H,l,m,r⟩ := refine_ae F h
  refine ⟨H,m,?_⟩
  intro z
  change 0 < H (S.hop p (-j) e z) → d ≤ (G z - H (S.hop p (-j) e z)) *
    aperture p z (S.hop p (-j) e z)
  intro hz
  have k := r _ hz (hz.trans_le (l _)).ne'
  rw [hop_hop_neg] at k
  have i : aperture p z (S.hop p (-j) e z) =
      rate p j (S.hop p (-j) e z).1.toAdd := by
    rw [aperture, rate, Real.exp_monotone.map_min,
      ← hop_time (S := S) (e := e), hop_hop_neg, min_comm]
  rw [i]
  exact k.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (l _) _) (rate_pos ..).le)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
