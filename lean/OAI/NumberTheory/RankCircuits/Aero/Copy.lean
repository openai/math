module

public import OAI.NumberTheory.RankCircuits.Aero.Alphabet
public import OAI.NumberTheory.RankCircuits.Bose.Assembly

/-! # Sharp copy estimate -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

open Chip

private def rowAt (s : S) : Pair S := ⟨s, 0⟩
private def tagAt (s : S) : Pair S := ⟨s, -1⟩
private def tags (F : Finset S) := F.image tagAt

private lemma tags_good (s : S) (F) : Good (rowAt s) (tags F) := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  exact Or.inl (show (-1:ℝ)<0 by norm_num)

private lemma tags_est {s : S} {F} (hs : s ∈ F) :
    ∃ c : ℝ, ∀ n : ℕ, |thermal p id (2^n) (rowAt s) (tags F)
      - W F * (n * Real.log 2)| ≤ c := by
  obtain ⟨c,h⟩ := doubling S K _ _ (tags_good s F)
  have eq : sites (rowAt s) (tags F) = F := by
    ext
    simp [sites,rowAt,tags,tagAt]
    rintro (rfl|g); exact hs
  refine ⟨2*c + |thermal p id 1 (rowAt s) (tags F)|, fun n => ?_⟩
  have hi := (h p id).iter n 1 zero_lt_one
  simp only [mul_one,eq,Finset.image_id,div_one] at hi
  convert! (abs_add_le _ _).trans (add_le_add hi (le_refl |thermal p id 1 (rowAt s) (tags F)|)) using 2
  ring

private abbrev strip (P : Market S K) (F : Finset S) (α : Type) :=
  ∑ i ∈ F, stamp P i (@id α)

private lemma strip_read [IsAlgClosed K] [Finite α] [Nonempty α]
    {F G : Finset S} {s} (hs : s ∈ F) (sub : F ⊆ G)
    (T : ℝ) (hT : Nat.card α ≤ T) :
    strip (sectorMarket p) G α ≤ strip (sectorMarket p) F α +
      coin (thermal p id T (rowAt s) (tags G) - thermal p id T (rowAt s) (tags F)
        + G.card) := by
  let := Fintype.ofFinite α
  let P := sectorMarket p
  let A := strip P F α
  have hA : Stock A := stock_sum fun _ _ => stock_stamp ..
  have t : 0 < T := lt_of_lt_of_le (by exact_mod_cast Nat.card_pos) hT
  obtain ⟨x,hx⟩ := UnitCode.exists_code p.ultra α
  let b := billPair (id : S → S) T
  have hb : bank p (insert (b (rowAt s)) ((tags F).image b)) x ≤ A := by
    refine hA.bank_le ?_
    intro u hu

    have h : u.site ∈ F ∧ u.score ≤ 0 := by
      simp only [Finset.mem_insert,tags, Finset.image_image,Finset.mem_image] at hu
      rcases hu with rfl|⟨i,hi,rfl⟩
      · exact ⟨hs, (zero_div _).le⟩
      · exact ⟨hi, div_nonpos_of_nonpos_of_nonneg (by norm_num [tagAt]) t.le⟩
    refine (stamp_port fun i _ =>
      add_nonpos h.2 (Real.log_nonpos (v.nonneg _) (hx.small i))).trans ?_
    exact (stamp_mono _ (g:=id) fun _ _ => congrArg x).trans
      (Finset.single_le_sum (f:=fun i => stamp P i (@id α)) (fun _ _ => (stock_stamp ..).pos) h.1)
  rw [map_add,← add_assoc]
  refine le_trans (b:=bank p ((tags G).image b) x + coin (G.card:ℝ)) ?_ ?_
  · have raw : ∑ i ∈ G, (stamp P i (@id α) + coin (-1)) ≤ bank p ((tags G).image b) x := by
      refine (stock_bank ..).gather (fun i hi => ?_)
      have e : (b (tagAt i)).score = -1/T := rfl
      rw [coin_move,neg_neg]
      refine (stamp_decode p hx (b (tagAt i)) (e.le.trans
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) t.le))).trans ?_
      exact add_le_add
        (port_le_bank (Finset.mem_image_of_mem b (Finset.mem_image_of_mem tagAt hi)))
        (coin_mono (by rw [e]; field_simp; linarith))
    simpa [strip,Finset.sum_add_distrib,← map_nsmul,nsmul_eq_mul,coin_move] using raw

  · refine add_le_add (le_trans ?_ (add_le_add hb le_rfl)) le_rfl
    apply bank_increment (coe_thermal p (tags_good s F) id t).symm
    rw [Finset.union_eq_right.mpr (Finset.image_subset_image (show tags F ⊆ tags G from Finset.image_subset_image sub))]
    exact (coe_thermal p (tags_good s G) id t).symm


private lemma strip_bound [IsAlgClosed K]
    {F G : Finset S} (hs : F.Nonempty) (sub : F ⊆ G) :
    ∃ c : ℝ, ∀ (α : Type) [Finite α] [Nonempty α],
      strip (sectorMarket p) G α ≤ strip (sectorMarket p) F α +
        coin ((W G - W F) * Real.log (Nat.card α) + c) := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨c,hc⟩ := tags_est p hs
  obtain ⟨d,hd⟩ := tags_est p (sub hs)
  refine ⟨c+d+W G * Real.log 2 + G.card, fun α _ _ => ?_⟩
  have h := Nat.card_pos (α := α)
  have k := Real.log_pos (show (1:ℝ)<2 by norm_num)
  let v := Real.log (Nat.card α)
  let n := ⌈v / Real.log 2⌉₊
  have lo : v ≤ n * Real.log 2 := (div_le_iff₀ k).mp (Nat.le_ceil _)
  have hi : ↑n - 1 < v / Real.log 2 :=
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one
      (div_nonneg (Real.log_nonneg (by exact_mod_cast h)) k.le))
  have ht : (Nat.card α:ℝ) ≤ 2^n := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rwa [Real.log_pow]
  refine (strip_read p hs sub _ ht).trans (add_le_add le_rfl (coin_mono ?_))

  linarith only [mul_le_mul_of_nonneg_left lo (p.width_nonneg _ ⟨s,hs⟩),
    mul_le_mul_of_nonneg_left ((lt_div_iff₀ k).mp hi).le (p.width_nonneg _ ⟨s,sub hs⟩),
    abs_le.mp (hc n), abs_le.mp (hd n)]

private lemma amortize {x y : EReal} {c : ℝ}
    (h : ∀ n : ℕ, n • x ≤ n • y + c) : x ≤ y := by
  by_contra! lt
  obtain ⟨a,ha1,ha2⟩ := EReal.exists_between_coe_real lt
  obtain ⟨b,hb1,hb2⟩ := EReal.exists_between_coe_real ha2
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(b-a))
  rw [div_lt_iff₀ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb1))] at hn
  have h' := (nsmul_le_nsmul_right hb2.le n).trans ((h n).trans
    (add_le_add_left (nsmul_le_nsmul_right ha1.le n) _))

  rw [← EReal.coe_nsmul,← EReal.coe_nsmul,← EReal.coe_add,
    EReal.coe_le_coe_iff,nsmul_eq_mul,nsmul_eq_mul] at h'
  linarith

variable [IsAlgClosed K] [Finite α] [Nonempty α]

private lemma strip_copy {F G : Finset S} (hs : F.Nonempty) (sub : F ⊆ G) :
    strip (sectorMarket p) G α ≤ strip (sectorMarket p) F α +
      coin ((W G - W F) * Real.log (Nat.card α)) := by
  obtain ⟨c,h⟩ := strip_bound p hs sub
  have pow (I : Type) [Fintype I] (F : Finset S) :
      repeatBy I (strip (sectorMarket p) F α) = strip (sectorMarket p) F (I → α) := by
    simp only [strip,map_sum,repeatBy_stamp]; rfl
  refine cost_ext fun x => amortize (c:=c) fun n => ?_
  rw [← add_assoc x, cost_coin,nsmul_add,add_assoc,← EReal.coe_nsmul, ← EReal.coe_add]
  have q := cost_mono (add_le_add_right (h (Fin n → α)) (repeatBy (Fin n) x))
  rw [← add_assoc, cost_coin,← pow, ← pow, ← map_add, ← map_add,
    cost_repeatBy, cost_repeatBy,Fintype.card_fin,Nat.card_fun,Nat.card_fin,
    Nat.cast_pow,Real.log_pow,mul_left_comm _ (n:ℝ),← nsmul_eq_mul] at q
  exact q


/-- Copy a reading to more sites. -/
lemma stamps_copy {F G : Finset S} (hs : F.Nonempty) (sub : F ⊆ G)
    {X : Type} (f : α → X) :
    ∑ i ∈ G, stamp (sectorMarket p) i f ≤
      ∑ i ∈ F, stamp (sectorMarket p) i f +
      coin ((W G - W F) * Real.log (Nat.card (Set.range f))) := by
  have e (i : S) :
      stamp (sectorMarket p) i ((@id _) ∘ Set.rangeFactorization f) =
        stamp (sectorMarket p) i f :=
    stamp_congr i (by simp)
  simpa only [strip,map_add,map_sum,pre_coin,pre_stamp,e] using
    pre_le_pre (Set.rangeFactorization f) (strip_copy p hs sub)
