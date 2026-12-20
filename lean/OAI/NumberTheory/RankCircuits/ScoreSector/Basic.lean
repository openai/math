module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! ## Basics on sector prices, scores and trials -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

namespace SameHist
variable {x y z : I → X}

lemma refl (L : Layout S X) (x : I → X) : L.SameHist x x :=
  fun s => ⟨.refl _, fun i => L.refl s (x i)⟩

lemma symm (h : L.SameHist x y) : L.SameHist y x := fun s => by
  obtain ⟨e, he⟩ := h s
  exact ⟨e.symm, fun i => L.symm (by simpa using he (e.symm i))⟩

lemma trans (h : L.SameHist x y) (h' : L.SameHist y z) : L.SameHist x z := fun s => by
  obtain ⟨e, he⟩ := h s
  obtain ⟨f, hf⟩ := h' s
  exact ⟨e.trans f, fun i => L.trans (he i) (hf _)⟩

lemma of_map {f : S → S'} (h : (L.map f).SameHist x y) : L.SameHist x y := fun s => by
  obtain ⟨e, he⟩ := h (f s)
  exact ⟨e, fun i => he i s rfl⟩

lemma push {f : X → Y} (h : L.SameHist x y) (hf : L.Local M f) :
    M.SameHist (fun i => f (x i)) (fun i => f (y i)) := fun s => by
  obtain ⟨e, he⟩ := h s
  exact ⟨e, fun i => hf s (he i)⟩

end SameHist

namespace IsScore

lemma const (L : Layout S X) (c : ℝ) : L.IsScore (fun _ => c) :=
  fun _ _ _ _ _ => rfl

lemma add (h : L.IsScore w) (h' : L.IsScore w') :
    L.IsScore (fun x => w x + w' x) := fun _ _ _ _ e => by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h e, h' e]

lemma sub (h : L.IsScore w) (h' : L.IsScore w') :
    L.IsScore (fun x => w x - w' x) := fun _ _ _ _ e => by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h e, h' e]

lemma neg (h : L.IsScore w) : L.IsScore (fun x => -w x) := fun _ _ _ _ e => by
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, h e]

lemma const_mul (h : L.IsScore w) (c : ℝ) : L.IsScore (fun x => c * w x) := fun _ _ _ _ e => by
  rw [← Finset.mul_sum, ← Finset.mul_sum, h e]

lemma sum {J : Type*} {w : J → X → ℝ} {s : Finset J} (h : ∀ j ∈ s, L.IsScore (w j)) :
    L.IsScore (fun x => ∑ j ∈ s, w j x) := fun _ _ _ _ e =>

  Finset.sum_comm.trans ((Finset.sum_congr rfl fun j hj => h j hj e).trans Finset.sum_comm)

lemma pull {f : Y → X} (h : L.IsScore w) (hf : M.Local L f) :
    M.IsScore (fun y => w (f y)) := fun _ _ _ _ e => h (e.push hf)

lemma map (h : L.IsScore w) (f : S → S') :
    (L.map f).IsScore w := fun _ _ _ _ e => h e.of_map

end IsScore

lemma At.isScore {s : S} (h : L.At s w) : L.IsScore w := fun _ _ _ _ e => by
  obtain ⟨σ, hσ⟩ := e s
  exact Fintype.sum_equiv σ _ _ fun i => h _ _ (hσ i)

lemma isScore_atom (s : S) (w : X → ℝ) : (atom s X).IsScore w :=
  (at_atom s w).isScore

lemma Pure.prod_of_sameHist [Fintype I] [CommMonoid K] (h : L.Pure T)
    {x y : I → X} (e : L.SameHist x y) :
    ∏ i, T (x i) = ∏ i, T (y i) := by
  obtain ⟨s, c, f, hf, he⟩ := h
  simp only [he, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_comm.trans ((Finset.prod_congr rfl ?_).trans Finset.prod_comm)
  intro i _
  obtain ⟨σ, hσ⟩ := e i
  exact Fintype.prod_equiv σ _ _ fun j => hf i _ _ (hσ j)

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.RankCircuits.ScoreSector.Trial

lemma len_pos (t : Trial L) : 0 < t.len := Fintype.card_pos

lemma cast_len_pos (t : Trial L) : 0 < (t.len : ℝ) := by exact_mod_cast t.len_pos

lemma local_word (t : Trial L) :
    t.M.Local (Layout.pi fun _ => L) t.word := fun _ _ _ h i => t.loc i _ h

variable {t : Trial L}

lemma Hist.flat (h : t.Hist) (hw : L.IsScore w) : t.Flat w :=
  fun a b => hw (h a b)

lemma flat_const (t : Trial L) (c : ℝ) : t.Flat (fun _ => c) :=
  fun _ _ => rfl

lemma score_const (t : Trial L) (c : ℝ) (a : t.A) :
    t.score (fun _ => c) a = t.len * c := by simp [score, len]

lemma score_add (t : Trial L) (w w' : X → ℝ) (a : t.A) :
    t.score (fun x => w x + w' x) a = t.score w a + t.score w' a :=
  Finset.sum_add_distrib

lemma Flat.add (h : t.Flat w) (h' : t.Flat w') : t.Flat (fun x => w x + w' x) :=
  fun a b => by rw [score_add, score_add, h a b, h' a b]

lemma Hist.read_eq [CommMonoid K] (h : t.Hist) (hT : L.Pure T) (a b : t.A) :
    t.read T a = t.read T b := hT.prod_of_sameHist (h a b)

lemma read_ne_zero_iff [Field K] {a : t.A} :
    t.read T a ≠ 0 ↔ ∀ i, T (t.word a i) ≠ 0 := by simp [read, Finset.prod_ne_zero_iff]

/-- Send letters along a local function. -/
def push (t : Trial L) {f : X → Y} (hf : L.Local M f) : Trial M where
  I := t.I
  A := t.A
  M := t.M
  word a i := f (t.word a i)
  loc i := hf.comp (t.loc i)

lemma Hist.push (h : t.Hist) {f : X → Y} (hf : L.Local M f) :
    (t.push hf).Hist := fun a b => (h a b).push hf

/-- Read letters of a finite layout. -/
def single [Finite X] (L : Layout S X) : Trial L where
  I := Unit
  A := X
  M := L
  word a _ := a
  loc _ := L.local_id

section
variable [Finite X]

lemma len_single (L : Layout S X) : (single L).len = 1 := by simp [single, len]

lemma score_single (L : Layout S X) (w : X → ℝ) :
    (single L).score w = w := by ext; simp [score, single]

lemma read_single [CommMonoid K] (L : Layout S X) (T : X → K) :
    (single L).read T = T := by ext; simp [read, single]

lemma payoff_single [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)
    (L : Layout S X) (w : X → ℝ) (T : X → K) (x : X) :
    (single L).payoff P w T x = P.real L T + w x := by
  rw [payoff, score_single, read_single, len_single, Nat.cast_one, div_one]
  rfl

end
end OAI.NumberTheory.RankCircuits.ScoreSector.Trial

variable [Field K] {v : AbsoluteValue K ℝ}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable (P : Price W v)

lemma sector_le {r : EReal}
    (h : ∀ t : Trial L, t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ r) :
    P.sector L w T ≤ r := by
  unfold sector
  exact iSup_le fun t => iSup_le fun ht => iSup_le fun a => iSup_le (h t ht a)

lemma payoff_le_sector {t : Trial L} {a : t.A} (ht : t.Flat w) (ha : t.read T a ≠ 0) :
    (t.payoff P w T a : EReal) ≤ P.sector L w T := by
  unfold sector
  exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le a (le_iSup_of_le ha le_rfl)))

lemma sector_zero_tensor (L : Layout S X) (w : X → ℝ) :
    P.sector L w 0 = ⊥ := by
  refine le_bot_iff.mp (P.sector_le fun t _ _ ha => False.elim ?_)
  exact read_ne_zero_iff.mp ha (Classical.arbitrary t.I) rfl

lemma sector_le_of_pull {U : Y → K} {u : Y → ℝ} {f : Y → X}
    (hf : M.Local L f) (hT : ∀ y, U y = T (f y)) (hw : ∀ y, u y = w (f y)) :
    P.sector M u U ≤ P.sector L w T := by
  rw [show U = _ from funext hT, show u = _ from funext hw]
  exact P.sector_le fun t ht _ ha => P.payoff_le_sector (t := t.push hf) ht ha

lemma sector_pull_le (w : X → ℝ) (T : X → K) {f : Y → X} (hf : M.Local L f) :
    P.sector M (fun y => w (f y)) (fun y => T (f y)) ≤ P.sector L w T :=
  P.sector_le_of_pull hf (fun _ => rfl) (fun _ => rfl)

lemma sector_equiv {U : Y → K} {u : Y → ℝ} (e : X ≃ Y) (he : L.Local M e)
    (hT : ∀ x, T x = U (e x)) (hw : ∀ x, w x = u (e x)) :
    P.sector L w T = P.sector M u U :=
  le_antisymm (P.sector_le_of_pull he hT hw) <|
    P.sector_le_of_pull he.symm (fun _ => by rw [hT, e.apply_symm_apply])
      (fun _ => by rw [hw, e.apply_symm_apply])

lemma sector_comap (L : Layout S X) (w : X → ℝ) (T : X → K) (e : Y ≃ X) :
    P.sector (L.comap e) (fun y => w (e y)) (fun y => T (e y)) = P.sector L w T :=
  P.sector_equiv e (L.local_comap e) (fun _ => rfl) (fun _ => rfl)

lemma sector_const_score [Finite X] (L : Layout S X) (c : ℝ) (hT : T ≠ 0) :
    P.sector L (fun _ => c) T = ↑(P.real L T + c) := by
  apply le_antisymm
  · refine P.sector_le fun t _ a ha => EReal.coe_le_coe_iff.mpr ?_
    have h := P.val_le_of_pull (T := tpi fun _ => T) (U := t.read T)
      t.local_word (fun _ => rfl)
    rw [P.val_eq_real _ (fun e => ha (congrFun e a)), P.val_tpi] at h
    simp only [P.val_eq_real _ hT] at h
    rw [← WithBot.coe_sum, WithBot.coe_le_coe, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← len] at h

    rw [payoff, score_const, div_le_iff₀ t.cast_len_pos, mul_comm (_ + _), mul_add]
    gcongr
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
    rw [← payoff_single P L (fun _ => c) T x]
    exact P.payoff_le_sector (flat_const _ _) (by rw [read_single]; exact hx)

lemma sector_zero_score [Finite X] (L : Layout S X) (hT : T ≠ 0) :
    P.sector L (fun _ => 0) T = ↑(P.real L T) := by rw [P.sector_const_score L _ hT, add_zero]

lemma entry_le_sector (L : Layout S X) (w : X → ℝ) {x : X} (hx : T x ≠ 0) :
    (Real.log (v (T x)) + w x : ℝ) ≤ P.sector L w T := by
  let N := Layout.subsingle S Unit
  let D : Unit → K := fun _ => T x
  have hd : D ≠ 0 := fun e => hx (congrFun e ())
  have h := P.val_const N (T x)
  rw [P.val_eq_real _ hd, logBot, ite_eq_right ((map_ne_zero v).mpr hx), WithBot.coe_eq_coe] at h
  rw [← h, ← P.sector_const_score N _ hd]
  exact P.sector_pull_le _ _ (N.local_const L x)

lemma sector_eq_bot :
    P.sector L w T = ⊥ ↔ T = 0 := by
  refine ⟨fun he => ?_, fun h => h ▸ P.sector_zero_tensor L w⟩
  by_contra h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  exact EReal.coe_ne_bot _ (le_bot_iff.mp ((P.entry_le_sector L w hx).trans_eq he))

lemma sector_add_const (L : Layout S X) (w : X → ℝ) (c : ℝ) (T : X → K) :
    P.sector L (fun x => w x + c) T = P.sector L w T + c := by
  have hh (w : X → ℝ) (c : ℝ) :
      P.sector L (fun x => w x + c) T ≤ P.sector L w T + c := by
    refine P.sector_le fun t ht a ha => ?_
    have hw : t.Flat w := fun a b => by
      simpa only [score_add, score_const, add_left_inj] using ht a b
    refine le_trans ?_ (add_le_add (P.payoff_le_sector hw ha) le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, payoff, payoff, score_add, score_const, ← add_assoc,
      add_div, mul_comm _ c, mul_div_cancel_right₀ c t.cast_len_pos.ne']
  refine le_antisymm (hh w c) ?_
  have h := add_le_add (hh (fun x => w x + c) (-c)) (le_refl (c : EReal))
  rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero,
    show (fun x => w x + c + -c) = w from funext fun _ => by simp] at h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
