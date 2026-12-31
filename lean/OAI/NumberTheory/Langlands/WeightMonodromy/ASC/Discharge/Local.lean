module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge.Return
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge.Ceiling
import OAI.NumberTheory.Langlands.ScoreTensorSlice
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Ceiling increments for local measurements
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- A comparison on a slice persists when its upper endpoint is reduced. -/
theorem slice_less {F G : Score L} {a b c : L} (hab : a ≤ b) (hbc : b ≤ c)
    (h : F.slice (hab.trans hbc) ≤ G.slice (hab.trans hbc)) :
    F.slice hab ≤ G.slice hab := by
  intro t
  rw [Score.ge_slice, Score.ge_slice, RankIcc.le_def, RankIcc.val_cut, RankIcc.val_cut]
  have e (x : L) : x ⊓ b ⊔ a = (x ⊓ c ⊔ a) ⊓ b := by
    rw [sup_comm (_ ⊓ c), sup_inf_assoc_of_le _ hab, inf_assoc, inf_eq_right.mpr hbc, sup_comm]
  rw [e,e (G.ge t)]
  have ht := h t
  rw [Score.ge_slice, Score.ge_slice, RankIcc.le_def, RankIcc.val_cut, RankIcc.val_cut] at ht
  exact inf_le_inf ht le_rfl

theorem increment_less {F G : Score2 L} {a b : L} (hab : a ≤ b) (h : F.slice hab ≤ G.slice hab) :
    F.pair (.ind b) - F.pair (.ind a) ≤ G.pair (.ind b) - G.pair (.ind a) := by
  rw [← Score.mean_slice F.l2.l1 hab, ← Score.mean_slice G.l2.l1 hab]
  exact Score.mean_monotone (F.l2.l1.slice hab) (G.l2.l1.slice hab) h

theorem plus_pair (F G : Score2 L) (c : ℝ) :
    (Score2.constant c + F).pair G = (Score.constant (L := L) c).pair G + F.pair G := by
  let H := Score2.constant (L := L) c
  exact ((F.pairGrid G).realizes_constant c).add_pair
    (F.realizes_fst G) (F.realizes_snd G) H.l2 F.l2 G.l2

theorem plus_pair_ind (F : Score2 L) (c : ℝ) (x : L) :
    (Score2.constant c + F).pair (.ind x) = c * rk x + F.pair (.ind x) := by
  simpa using plus_pair F (.ind x) c

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]

/-- Pointwise upper bound on display interval gives slice inequality. -/
theorem slice_constant {E : Grid Ω L} {F : Score L} {z : Ω → ℝ}
    (h : E.Realizes F z)
    {A B : Set Ω} (hA : UpperEvent A) (hB : UpperEvent B) (hab : A ⊆ B)
    {c : ℝ} (hc : ∀ ω ∈ B \ A, z ω ≤ c) :
    F.slice (E.cut_mono hA hB hab) ≤ (Score.constant c).slice (E.cut_mono hA hB hab) := by
  intro t
  rw [Score.ge_slice, Score.ge_slice, RankIcc.le_def, RankIcc.val_cut, RankIcc.val_cut,
    Score.ge_constant]
  split
  · exact sup_le_sup (inf_le_inf le_top le_rfl) le_rfl
  · rename_i ht
    refine sup_le ?_ le_sup_right
    rw [← h.cut_ge, ← E.cut_inter (h.event_ge _) hB]
    exact (E.cut_mono ((h.event_ge _).inter hB) hA (by
      intro ω hw
      by_contra hn
      exact ht (le_trans hw.1 (hc _ ⟨hw.2,hn⟩)))).trans le_sup_right

end

open GaloisReciprocity

variable {S : Static} {X Y : Screen S} {A B : Alphabet}

theorem Local.bound {b : Beam X Y} {p : Port B A} {Z : S.Flag B} {T : Y.Flag A}
    (h : Local b p Z T)
    (exactRanks : ∀ x : X.Cut A, rk (b.cut x) = rk x)
    {d e : S.Cut B} (hde : d ≤ e) (c : ℝ)
    (hs : Z.slice hde ≤ (Score.constant c).slice hde)
    {x : X.Cut A} (hdx : X.push p (X.st d) ≤ x) (hxe : x ≤ X.push p (X.st e)) :
    T.pair (.ind (b.cut x)) - T.pair (.ind (b.cut (X.push p (X.st d)))) ≤
      c * (rk x - rk (X.push p (X.st d))) := by
  obtain ⟨q,H,he,hq⟩ := h
  have ha : q.Apart p := by
    have hu (x : A) (a : finiteKit.unit) : q.put x a = x := by
      rw [show a = q.get x from rfl, Port.put_get]
    intro x a b
    rw [hu,hu]
  let P := (Y.registers ha).swap
  have tensor (U : S.Flag B) :
      (Y.run p (Y.play U) + Y.run q H).toScore = P.tensor U H := rfl
  let y := X.push p (X.st d)
  let R : Y.Flag A := Score2.constant c + Y.run q H
  have sl : T.slice (P.left_mono hde) ≤ R.slice (P.left_mono hde) := by
    simp only [R, he, Y.play_run]
    rw [← Rack.run_constant Y.toRack p, ← Y.play_constant]
    rw [tensor, tensor, P.slice_tensor_left, P.slice_tensor_left]

    exact (P.sliceLeft hde).tensor_mono hs le_rfl
  suffices T.pair (.ind (b.cut x)) - T.pair (.ind (b.cut y)) ≤
      R.pair (.ind (b.cut x)) - R.pair (.ind (b.cut y)) by
    simpa only [R, plus_pair_ind, hq, add_zero, exactRanks, ← mul_sub] using this
  have ep (d : S.Cut B) : b.cut (X.push p (X.st d)) = P.left d := by
    rw [b.cut_push, b.cut_st]; rfl
  rw [ep]
  have hx : P.left d ≤ b.cut x := ep d ▸ b.monotone hdx
  have hx' : b.cut x ≤ P.left e := ep e ▸ b.monotone hxe
  exact increment_less hx (slice_less hx hx' sl)

theorem Local.mean {b : Beam X Y} {p : Port B A} {Z : S.Flag B} {T : Y.Flag A}
    (h : Local b p Z T)
    (exactRanks : ∀ x : X.Cut A, rk (b.cut x) = rk x) :
    T.mean = X.rank * Z.mean := by
  obtain ⟨q,H,rfl,hq⟩ := h
  have hzero : (Y.run q H).mean = 0 := by simpa using hq ⊤
  have e : Y.rank = X.rank := by simpa using exactRanks ⊤
  have h₁ := (Y.play (S.run p Z)).l2.l1
  have h₂ := (Y.run q H).l2.l1
  rw [Score2.toScore_add, Score.mean_add h₁ h₂, hzero, add_zero, Y.mean_play, Rack.mean_run, e]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

open GaloisReciprocity

variable {S : Static} {X : Screen S} {I : Type} [Fintype I] {Y : I → Screen S}
  {A B : Alphabet}

/-- Fee with station rewards added. -/
structure Till (D : Degree (X.Cut A)) (b : ∀ i, Beam X (Y i))
    (F : ∀ i, (Y i).Flag A) (d : Degree (X.Cut A)) : Prop where
  cut (x) : d x = D x + ↑(∑ i, (F i).pair (.ind ((b i).cut x)))
  lovasz (U : X.Flag A) (hb : U.Bounded) :
    d.lovasz U = D.lovasz U + ↑(∑ i, ((b i).flag U).pair (F i))

variable {D d : Degree (X.Cut A)} {b : ∀ i, Beam X (Y i)}
  {p : Port B A} {F : ∀ i, (Y i).Flag A}

theorem Till.total (h : Till D b F d) :
    d.total = D.total + ∑ i, (F i).mean := by
  apply EReal.coe_eq_coe_iff.mp
  simpa using h.cut ⊤

theorem Safe.ne_bot (h : Safe D p) (v : S.Cut B) : D (X.push p (X.st v)) ≠ ⊥ := by
  rw [← X.st_push]
  exact ne_bot_of_le_ne_bot D.top_ne_bot (h v ⊤ le_top)

theorem Till.ne_bot (h : Till D b F d) (safe : Safe D p) (v : S.Cut B) :
    d (X.push p (X.st v)) ≠ ⊥ := by
  rw [h.cut]
  rw [← EReal.coe_toReal (D.ne_top _) (safe.ne_bot v), ← EReal.coe_add]
  exact EReal.coe_ne_bot _

theorem Joint.mean {Z : I → S.Flag B} {W : S.Flag B}
    (h : Joint Z W) : W.mean = ∑ i, (Z i).mean := by
  obtain ⟨E,a,M,ha,hw,_⟩ := h
  rw [hw.mean, MeasureTheory.integral_finsetSum _
    (fun i _ => (ha i).integrable (Z i).l2.l1)]
  exact Finset.sum_congr rfl fun i _ => (ha i).mean.symm

theorem Joint.bounded {Z : I → S.Flag B} {W : S.Flag B}
    (h : Joint Z W) : W.Bounded := by
  obtain ⟨E,a,M,_,hw,hb⟩ := h
  have hsum ω : |∑ i, a i ω| ≤ ∑ _i : I, M :=
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => hb _ _)
  exact ⟨_,_,
    ((E.realizes_constant _).le_iff hw).mpr (.of_forall fun ω => (abs_le.mp (hsum ω)).1),
    (hw.le_iff (E.realizes_constant _)).mpr (.of_forall fun ω => (abs_le.mp (hsum ω)).2)⟩

variable {Z : I → S.Flag B} {W : S.Flag B}

theorem Till.ceiling (h : Till D b F d) (safe : Safe D p) (hr : ExactRanks b A)
    (loc : ∀ i, Local (b i) p (Z i) (F i))
    {v w : S.Cut B} (hvw : v ≤ w) (c : I → ℝ)
    (hc : ∀ i, (Z i).slice hvw ≤ (Score.constant (c i)).slice hvw) :
    Ceiling d (X.push p (X.st v)) (X.push p (X.st w)) (∑ i, c i) := by
  intro x hx hx'
  rw [h.cut, h.cut, add_assoc, ← EReal.coe_add]
  apply add_le_add
  · rw [← X.st_push] at hx ⊢
    exact safe _ _ hx
  apply EReal.coe_le_coe
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (loc i).bound (hr i) hvw _ (hc i) hx hx'

/-- Passive compensation majorant. -/
theorem Till.majorant (h : Till D b F d) (safe : Safe D p) (hr : ExactRanks b A)
    (loc : ∀ i, Local (b i) p (Z i) (F i)) (joint : Joint Z W) (x : X.Cut A) :
    d x ≤ ↑((X.play (S.run p W)).pair (.ind x)) := by
  have hB := X.play_bounded (S.run_bounded p joint.bounded)
  obtain ⟨E,a,M,ha,hw,hb⟩ := joint
  refine majorant_sum _ _ hB a (fun i => (ha i).event_ge) hw.event_ge hb
    (fun s => X.push p (X.st (E.cut s))) ?_ ?_ (fun _ _ => h.ne_bot safe _) ?_ ?_ x
  · simp

  · intro s t hs ht hst
    rw [← inf_eq_left, ← Rack.push_inf, ← Screen.st_inf,
      inf_eq_left.mpr (E.cut_mono hs ht hst)]
  · intro t
    rw [hw.cut_ge, X.ge_play, S.ge_run, X.st_push]
  · intro s t hs ht hst c hc
    exact h.ceiling safe hr loc (E.cut_mono hs ht hst) c
      (fun i => slice_constant (ha i) hs ht hst (hc i))

theorem Till.mean (h : Till D b F d) (hr : ExactRanks b A)
    (loc : ∀ i, Local (b i) p (Z i) (F i)) (joint : Joint Z W) :
    d.total = D.total + (X.play (S.run p W)).mean := by
  rw [h.total, X.mean_play, S.mean_run, joint.mean, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (loc i).mean (hr i)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge
