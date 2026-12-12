module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ColumnConversion

/-!
# Collecting jet estimates at thin aspect ratio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Real (exp log)
open MatrixApprox

open Line

variable [IsSurface S] {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}
variable {t : Scope S} {f g h : S → ℂ} {L : Line S}
variable {p m n : ℕ}

variable {q l k : ℕ} {C : ℝ} {a : S → ℂ}

variable [CompactSpace S] [Fintype ι] [DecidableEq ι]

namespace Sound

variable (H : Sound s P) (ht : t.Ready s P)
include H ht

lemma extra_bound :
    ∃ C > 0, ∀ p n : ℕ, 1 ≤ p → p ≤ n → ∀ x ∈ wet P,
      MatSmall (C*n) (s.extra P t p n n x) := by
  obtain ⟨d,hd,h⟩ := H.streak ht zero_lt_one
  obtain ⟨D⟩ := H.shade
  let b := D.C*D.C
  have hb : 0 < b := mul_pos D.cp D.cp
  let C := max b (d+1)
  have hc : 0 < C := hb.trans_le (le_max_left ..)
  refine ⟨C,hc,fun p n hp hn x hx => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hp.trans hn
  have hm : MatSmall b (s.mat P n n) :=
    fun _ _ => (D.G_bound ..).trans
      ((div_le_self hb.le (one_le_pow₀ D.one_lt.le)).trans (toExp b))
  unfold Seed.extra Seed.obst
  rintro (i|i) (j|j)
  · exact hm.neg.mono ((le_max_left ..).trans (le_mul_of_one_le_right hc.le hn')) i j
  · exact (MatSmall.one.mono (by positivity : 0 ≤ C*n) (K := ℂ)) i j
  · refine (h x hx p n).mono ?_ i j
    calc _ ≤ (d+1)*n := by rw [add_mul]; gcongr
         _ ≤ C*n := by gcongr; exact le_max_right ..
  · simpa using (Real.exp_pos _).le

lemma transfer :
    ∃ q : ℕ, ∀ᶠ C : ℝ in atTop, ∀ p n : ℕ, 1 ≤ p → q*p ≤ n → ∀ x ∈ wet P,
      ∃ (M : Matrix (Raw ι n n) (Raw ι (2*n) (n/2)) ℂ)
        (J : Matrix ((ι × Fin n) ⊕ Fin p) (ι × Fin (2*n)) ℂ),
        s.extra P t p n n x * M = J * s.obst P (2*n) (n/2) ∧
        J * s.tide P t p (2*n) x = Matrix.fromRows 0 1 ∧
        MatSmall (C*p) M ∧ (∀ i j, dock i ≠ dock j → M i j = 0) ∧ MatSmall (C*n) J := by
  obtain ⟨q,hq,hs⟩ := seals H.legal ht.coord
  obtain ⟨d,hd,he⟩ := H.extra_bound ht
  refine ⟨2*q,?_⟩
  filter_upwards [eventually_ge_atTop (q : ℝ),
    eventually_ge_atTop (d + 1 + 2 * (Fintype.card ι : ℝ))]
    with C hC hC' p n hp hn x hx
  rw [mul_assoc] at hn
  obtain ⟨a,ha⟩ := hs x hx p hp
  refine ⟨_,_,factor (H.cast_graph ht hx ha (by omega) (by omega)),
    factor_tide (H.cast_tide ht hx ha (by omega) (by omega)),
    (stamp_cost ha).mono (by gcongr), ?_, ?_⟩
  · intro i j hne; simp [imprint,hne.symm]
  · intro i j
    refine ((he p n hp ((Nat.le_mul_of_pos_left p hq).trans (by omega)) x hx).mul
      (stamp_cost ha)).mono ?_ i (Sum.inr j)
    apply le_trans _ (mul_le_mul_of_nonneg_right hC' (by positivity))
    apply le_trans (add_le_add le_rfl (Real.log_le_self (by positivity)))
    simp [Raw]
    have : (q : ℝ)*p ≤ n := by exact_mod_cast (show q*p ≤ n by omega)
    linarith

lemma right_inv :
    ∃ q : ℕ, ∀ᶠ C : ℝ in atTop, ∀ p n : ℕ, 1 ≤ p → q*p ≤ n → ∀ x ∈ wet P,
      ∃ B : Matrix (ι × Fin n) (Fin p) ℂ, s.jets P t p n x * B = 1 ∧ MatSmall (C*p) B := by
  obtain ⟨q,_,hs⟩ := seals H.legal ht.coord
  obtain ⟨d,_,he⟩ := H.tide_streak ht zero_lt_one
  refine ⟨q,?_⟩
  filter_upwards [eventually_ge_atTop (d + 2*q + (Fintype.card ι : ℝ)*q)]
    with C hC p n hp hn x hx
  obtain ⟨a,ha⟩ := hs x hx p hp
  have h := H.cast_tide ht hx ha hn (le_of_eq (zero_add _)) (k := 0)
  rw [Matrix.mul_assoc] at h
  refine ⟨_,factor_extra h,fun i j => ?_⟩
  have hw : MatSmall (d*p + 1*((q*p:ℕ):ℝ))
      ((0 : Matrix (ι × Fin 0) (Fin p) ℂ).fromRows (s.tide P t p (q*p) x)) := by
    rintro (⟨_,z⟩|u) v
    · exact z.elim0
    · exact he x hx p (q*p) u v
  refine ((stamp_cost ha).mul hw).mono ?_ (Sum.inl i) j
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (by positivity))
  apply le_trans (add_le_add le_rfl (Real.log_le_self (by positivity)))
  simp [Raw]
  exact le_of_eq (by ring)

end Sound

private def ThinEnough (δ : ℝ) (R : ℕ → ℕ → Prop) :=
  ∀ p n : ℕ, 1 ≤ p → (p : ℝ) ≤ δ*n → R p n

private lemma pay (c : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ δ in 𝓝 0, ThinEnough δ (fun p n => c*p ≤ ε*n) := by
  filter_upwards [(continuousAt_const.mul continuousAt_id).tendsto
    (Iic_mem_nhds (by simpa using h : max c 0 * 0 < ε))] with δ hd p n _ hp
  calc c*p ≤ max c 0 * (δ*n) := by gcongr; exact le_max_left ..
       _ ≤ ε*n := by rw [← mul_assoc]; gcongr; exact hd

private lemma payN (q : ℕ) :
    ∀ᶠ δ in 𝓝 0, ThinEnough δ (fun p n => q*p ≤ n) := by
  filter_upwards [pay q zero_lt_one] with δ hd p n hp hn
  have h := hd p n hp hn
  simp only [one_mul] at h
  exact_mod_cast h

private lemma payError {a d : ℝ} (c : ℝ) (ha : 0 < a) (hd : 6*a ≤ d) :
    ∀ᶠ δ in 𝓝 0, ThinEnough δ (fun p n =>
      ∀ m : ℕ, n/2 ≤ m → -d*m + c*p ≤ -a*n) := by
  filter_upwards [pay c ha,payN 2] with δ h h' p n hp hn m hm
  have := h' p n hp hn
  have hle : (n:ℝ) ≤ 3*m := by exact_mod_cast (show n ≤ 3*m by omega)
  linarith only [h p n hp hn, mul_le_mul_of_nonneg_left hle ha.le,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]

private lemma payBound {ε : ℝ} (c : ℝ) (h : 0 < ε) :
    ∀ᶠ δ in 𝓝 0, ThinEnough δ (fun p n =>
      c*p + ε/6*n ≤ ε*n ∧ c*p + ε/6*(↑(2*n) : ℝ) ≤ ε*n ∧
      ε/6*(n+n : ℝ) + c*p ≤ ε*n ∧
      ε/6*((↑(n/2) : ℝ) + (↑(2*n) : ℝ)) + c*p ≤ ε*n) := by
  filter_upwards [pay c (half_pos h)] with δ hd p n hp hn
  have hn' : ((n/2:ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n _
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hd p n hp hn,mul_nonneg h.le (Nat.cast_nonneg n),mul_le_mul_of_nonneg_left hn' h.le]

lemma Sound.jetKits (H : Sound s P) (ht : t.Ready s P) : s.JetKits P t := by
  obtain ⟨df,hdf,fwd⟩ := H.rift ht
  obtain ⟨dt,hdt,bwd⟩ := H.tide_rift ht
  obtain ⟨dc,hdc,c,hc,b,hb,col⟩ := H.rift_back ht
  obtain ⟨q,hq⟩ := H.transfer ht
  obtain ⟨v,hv⟩ := H.right_inv ht
  obtain ⟨C,hC,htrans,hinv⟩ := ((eventually_ge_atTop c).and (hq.and hv)).exists
  let a := min df (min dt dc) / 6
  have ha : 0 < a := by unfold a; positivity
  have had : 6*a ≤ df ∧ 6*a ≤ dt ∧ 6*a ≤ dc := by
    rw [← le_min_iff,← le_min_iff]; unfold a; exact le_of_eq (by ring)
  refine ⟨a,ha,C,hc.trans_le hC,b,hb,fun ε hε => ?_⟩
  have hε' : 0 < ε/6 := by positivity
  obtain ⟨cf,_,u,hu,fw⟩ := fwd _ hε'
  obtain ⟨ct,_,w,hw,bw⟩ := bwd _ hε'
  obtain ⟨cj,_,jj⟩ := H.streak ht hε'
  obtain ⟨ce,_,ee⟩ := H.tide_streak ht hε'
  refine ⟨min u w, lt_min hu hw,
    ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      (Eventually.filter_mono nhdsWithin_le_nhds ?_)).exists⟩
  filter_upwards [payError cf ha had.1, payError ct ha had.2.1, payError c ha had.2.2,
    payBound cf hε, payBound ct hε, payBound cj hε, payBound ce hε, payN q, payN v]
    with δ ef et ec pf pt pj pe pq pv p n hp hn
  refine ⟨_, fun x hx => (jj x hx p n).mono (pj p n hp hn).1,
    fun x hx => (ee x hx p (2*n)).mono (pe p n hp hn).2.1,
    fun _ hx => H.hol_tide ht hx, hinv p n hp (pv p n hp hn),
    ?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨M,J,hM,hE,h⟩ := htrans p n hp (pq p n hp hn) x hx
    have hp' : 0 ≤ C*p := mul_nonneg (hc.trans_le hC).le (Nat.cast_nonneg _)
    exact ⟨M,1,1,J,hM,hE,Matrix.one_mul _,Matrix.one_mul _,
      MatSmall.one.mono hp',MatSmall.one.mono hp',h⟩
  · intro i z h₁ h₂
    obtain ⟨B,herr,hB,h⟩ := fw p n n i z h₁ (h₂.trans (Real.exp_le_exp.mpr (min_le_left ..)))
    exact ⟨B,herr.mono (ef p n hp hn n (Nat.div_le_self ..)),hB.mono (pf p n hp hn).2.2.1,h⟩
  · intro i z h₁ h₂
    obtain ⟨B,herr,hB,h⟩ := bw p (2*n) (n/2) i z h₁
      (h₂.trans (Real.exp_le_exp.mpr (min_le_right ..)))
    exact ⟨B,herr.mono (et p n hp hn _ le_rfl),hB.mono (pt p n hp hn).2.2.2,h⟩
  · intro i z h₁ h₂
    obtain ⟨B,herr,hB⟩ := col p n n i z h₁ h₂
    exact ⟨B,herr.mono (ec p n hp hn n (Nat.div_le_self ..)),hB.mono (by gcongr)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
