module

public import OAI.NumberTheory.Langlands.Separation.ChainGust
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Tuned projection chains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

open ArrayLens Score Filter

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    {E : C} {L m : ℕ}

theorem SlotChain.step_last_sq {D : WordFamily L E} (h : SlotChain m D)
    {Q : WordScore L m E} (hq : Q.L2) (i : Fin m) (hi : (slot _ i).Idle Q) :
    stepSq D (m-1) ≤ (D m).nd2 Q ^ 2 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have d := drops_place (h.drops (Nat.lt_succ_self m))
      (Equiv.swap (Fin.last m) i).toEmbedding
    have hi' : (Equiv.swap (Fin.last m) i).toEmbedding (Fin.last m) = i := by simp
    rw [hi'] at d
    have hd := d.min hq hi
    rw [nd2_place, (h.sym le_rfl)] at hd
    exact pow_le_pow_left₀ (nd2_nonneg ..) hd 2

local notation "rt" => Real.sqrt

private theorem step_est (hm : 0 < m) {D : WordFamily L E} (h : SlotChain m D)
    {F : WordScore L m E} (hf : F.L2) {H : ℝ}
    (hc : ∑ i, slotSwitch F i ^ 2 ≤ H)
    (hd : (F.scale (rt m)).nd2 (D m) ≤ 1) :
    stepSq D (m-1) ≤ (1 + rt H)^2 := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => slotSwitch F i ^ 2) Finset.univ_nonempty
  have hs : rt m * slotSwitch F i ≤ rt H := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_trans (by simpa using Finset.sum_le_sum hi) hc
  obtain ⟨Q,hq⟩ := exists_projects (slot (Bits L) i).mat hf
  have hfix : (slot _ i).Idle (Q.scale (rt m)) := fun g => by
    rw [MatIso.act_scale, hq.fixed g]
  refine (h.step_last_sq (hq.l2.scale _) i hfix).trans ?_
  apply pow_le_pow_left₀ (nd2_nonneg ..)
  refine (nd2_triangle (h.l2 _) (hf.scale (rt m)) (hq.l2.scale _)).trans ?_
  rw [nd2_comm, nd2_scale _ _ (by positivity)]
  rw [slotSwitch_eq] at hs
  exact add_le_add hd (le_trans (mul_le_mul_of_nonneg_left (drops_cost hq)
    (by positivity)) hs)

def ChainsAt (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    (κ H : ℝ) (m t L : ℕ) (ε : ℝ) : Prop :=
  ∀ s : Finset (Gate L m), s.card ≤ t →
    ∃ E : C, ∃ D : WordFamily L E, SlotChain m D ∧ 0 < len C E ∧
      m * κ ≤ (D m).gwidth (breeze L m) ∧ stepSq D (m-1) ≤ H ∧
      ∀ g ∈ s, (D m).moved2 g ≤ ε

private theorem prepare {κ H ε : ℝ} (hm : 0 < m)
    {t : ℕ}
    (h : LightAt C κ H m (t + Fintype.card (Equiv.Perm (Fin m))) L
      (min 1 (min (κ/4) (ε/3)) / rt m)) :
    ChainsAt C (κ/2) ((1 + rt H)^2) m t L ε := by
  classical
  intro s hs
  let u := s ∪ Finset.univ.image (shuffles L m)
  obtain ⟨E,F,hF⟩ := h u ((Finset.card_union_le ..).trans (Nat.add_le_add hs
    (Finset.card_image_le.trans (le_of_eq Finset.card_univ))))
  let G := F.scale (rt m)
  have hg : G.Bounded := hF.bounded.scale _
  obtain ⟨P,hP⟩ := exists_projects (shuffles L m) hg.l2
  have sym : SymmetricWord P := fun p => by rw [← shuffles_act, hP.fixed p]
  obtain ⟨D,hD,rfl⟩ := SlotChain.exists_top (hP.bounded hg) sym
  have pos : 0 < rt m := by positivity
  have mov : ∀ g ∈ u, G.moved2 g ≤ min 1 (min (κ/4) (ε/3)) := by
    intro g hgu
    rw [moved2_scale _ _ pos.le, mul_comm]
    exact (le_div_iff₀ pos).mp (hF.motion _ hgu)
  have hd := hP.le_motions fun p => mov _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
  simp only [le_min_iff] at hd
  refine ⟨E,D,hD,hF.positive,?_,step_est hm hD hF.bounded.l2 hF.cost hd.1,?_⟩
  · have hi : m * κ ≤ G.gwidth (breeze L m) := by
      rw [scale_gwidth _ _ pos.le]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hF.width pos.le)
      rw [← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
    have le : rt m ≤ m := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [show (1:ℝ) ≤ m from by exact_mod_cast hm]
    have err : 2 * rt m * G.nd2 (D m) ≤ 2 * m * (κ/4) :=
      mul_le_mul (by gcongr) hd.2.1 (nd2_nonneg ..) (by positivity)
    linarith [breeze_width hg.l2 hP.l2]
  · intro g hg'
    have := mov g (Finset.mem_union_left _ hg')
    simp only [le_min_iff] at this
    linarith [(abs_le.mp (abs_moved2_sub hg.l2 hP.l2 g)).1]

theorem UniformLight.chains {P : ClassPred} (h : UniformLight P) :
    ∃ κ > 0, ∃ H > 0, ∀ m > 0, ∀ t, ∀ ε > 0, ∀ᶠ L in atTop,
      ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
        P C → ChainsAt C κ H m t L ε := by
  obtain ⟨κ,hκ,H,hH,h⟩ := h
  refine ⟨κ/2, by positivity, (1 + rt H)^2, by positivity, ?_⟩
  intro m hm t ε he
  filter_upwards [h m hm (t + Fintype.card (Equiv.Perm (Fin m)))
    (min 1 (min (κ/4) (ε/3)) / rt m) (by positivity)]
    with L h C _ _ _ _ hC
  exact prepare hm (h C hC)

private theorem plateau {κ H ε : ℝ} (hκ : 0 < κ) (hH : 0 < H) (he : 0 < ε)
    (N : ℕ) :
    ∃ m > 0, ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) → f (m-1) ≤ H →
      ∃ k, k + N < m ∧ f (k+N) ≤ f k + ε ∧
        ((m:ℝ)-(k+1 : ℕ)) * H ≤ (κ/4)^2 * m := by
  obtain ⟨r,hr⟩ := exists_nat_gt (H/ε)
  obtain ⟨b,hb⟩ := exists_nat_gt ((↑(r*N) * H)/(κ/4)^2)
  rw [div_lt_iff₀ he] at hr
  rw [div_lt_iff₀ (by positivity), mul_comm (b:ℝ)] at hb
  refine ⟨b+r*N+1, by omega, ?_⟩
  intro f hf hu
  rw [Nat.add_sub_cancel] at hu
  by_contra! no
  have low : ∀ i ≤ r, i * ε ≤ f (b+i*N) := by
    intro i hi
    induction i with
    | zero => simpa using hf b
    | succ i ih =>
      have hn := Nat.mul_le_mul_right N hi
      rw [Nat.succ_mul] at hn
      have hn' := no (b+i*N) (by omega)
      have gt : f (b+i*N) + ε < f (b+i*N+N) := by
        by_contra! hbad
        apply not_le_of_gt (hn' hbad)
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hH.le)
          (hb.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show b ≤ b+r*N+1 by omega))
            (sq_nonneg _)))
        rw [sub_le_iff_le_add]
        exact_mod_cast (show b+r*N+1 ≤ r*N+(b+i*N+1) by omega)
      rw [Nat.cast_succ, Nat.succ_mul, ← Nat.add_assoc]
      linarith [ih (by omega)]
  exact (hr.trans_le (low _ le_rfl)).not_ge hu

structure Tuned (N : ℕ) (H η ε : ℝ) (s : ∀ n, Finset (Gate L n))
    (D : WordFamily L E) : Prop extends SlotChain N D where
  positive : 0 < len C E
  mass : η ≤ stepMass D 0
  cost : ∀ n < N, stepSq D n ≤ H
  flat : ∀ n < N, stepSq D n ≤ stepSq D 0 + ε
  motion : ∀ n ≤ N, ∀ g ∈ s n, (D n).moved2 g ≤ ε
  base : ∃ B : Score (Sb E), B.Bounded ∧ ∀ {n} (e : Fin 0 ↪ Fin n),
    place e (D 0) = B.diag _

private abbrev TestsIx (m : ℕ) := Σ n : Fin (m+1), Fin n ↪ Fin m

private theorem lift_table (m : ℕ) {t : ℕ} (s : ∀ n, Finset (Gate L n))
    (hs : ∀ n, (s n).card ≤ t) :
    ∃ u : Finset (Gate L m), u.card ≤ Fintype.card (TestsIx m) * t ∧
      ∀ n ≤ m, ∀ g ∈ s n, ∀ e : Fin n ↪ Fin m, (places e).mat g ∈ u := by
  classical
  let v : TestsIx m → Finset (Gate L m) := fun i =>
    (s i.1).image (places i.2).mat
  refine ⟨Finset.univ.biUnion v, Finset.card_biUnion_le_card_mul _ _ _
    (fun i _ => Finset.card_image_le.trans (hs _)), ?_⟩
  intro n hn g hg e
  exact Finset.mem_biUnion.mpr
    ⟨⟨⟨n,by omega⟩,e⟩,Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩

def UniformTuned (P : ClassPred) : Prop :=
  ∃ H > 0, ∃ η > 0, ∀ (N t : ℕ), ∀ ε > 0, ∀ᶠ L in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      P C → ∀ s : ∀ n, Finset (Gate L n), (∀ n, (s n).card ≤ t) →
        ∃ E : C, ∃ D : WordFamily L E, Tuned N H η ε s D

universe u

theorem UniformLight.tuned {P : ClassPred.{u}} (h : UniformLight P) :
    UniformTuned P := by
  obtain ⟨κ,hκ,H,hH,h⟩ := h.chains
  obtain ⟨η,hη,hmass⟩ := mass_high.{u} hκ H
  refine ⟨H,hH,η,hη,?_⟩
  intro N t ε he
  obtain ⟨m,hm,hk⟩ := plateau hκ hH he N
  filter_upwards [h m hm (Fintype.card (TestsIx m) * t) ε he] with L h C _ _ _ _ hC s hs
  obtain ⟨u,hu,hext⟩ := lift_table m s hs
  obtain ⟨E,D,hD,hp,hg,hstep,hmov⟩ := h C hC u hu
  obtain ⟨k,hk,hflat,hgap⟩ := hk _ (stepSq_nonneg D) hstep
  refine ⟨_, shifted D k, hD.shift hk.le, ?_, ?_, ?_, ?_, ?_,
    D k, hD.bounded _, place_shifted_zero D k⟩
  · rw [copies.len_eq, Nat.card_eq_fintype_card]
    positivity
  · rw [stepMass_shifted]
    exact hmass hD hg hstep (by omega) hgap
  · intro n hn
    rw [stepSq_shifted]
    exact le_trans (hD.step_mono (by omega) (by omega)) hstep
  · intro n hn
    rw [stepSq_shifted, stepSq_shifted]
    exact (hD.step_mono (by omega) hk).trans hflat
  · intro n hn g hg'
    rw [shifted, moved2_absorb]
    refine (hD.motion (by omega) (le_refl m) _).trans (hmov _ ?_)
    simpa only [places, slots_trans, mat_trans] using
      hext n (by omega) g hg' ((Fin.natAddEmb k).trans (Fin.castLEEmb (by omega)))

end OAI.NumberTheory.Langlands.Separation
