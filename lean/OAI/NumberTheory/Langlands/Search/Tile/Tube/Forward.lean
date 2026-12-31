module

public import OAI.NumberTheory.Langlands.Search.Tile.Tube

/-!
# Forward transitions and tight footprints

A mask (column-closed set of dots) gives an accumulated endpoint. Adding a
ready dot gives the next child tube, as long as all the dots used are within
a **tight** footprint — one where rank increase is maximal. All column-closed
subsets remain tight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Tile.Tube

variable {g n : ℕ} {a : Ax g} {L : Type} [CompleteLattice L]
variable {S R : Set (Dot g n a)} {q : Dot g n a}
variable (p : Tube g n L) (w : World g n L) (z : Zoom g n a)

/-- Accumulated endpoint. -/
def acc (S : Set (Dot g n a)) : L :=
  p.bot ⊔ ⨆ q ∈ S, p.tip w z q

def forward (S : Set (Dot g n a)) (q : Dot g n a) : Tube g n L :=
  p.focus w z q (p.acc w z S)

lemma forward_bot (S q) : (p.forward w z S q).bot = p.acc w z S := rfl

lemma bot_le_acc : p.bot ≤ p.acc w z S := le_sup_left

lemma acc_empty : p.acc w z ∅ = p.bot := by simp [acc]

lemma tip_le_acc (h : q ∈ S) : p.tip w z q ≤ p.acc w z S :=
  le_sup_of_le_right (le_iSup₂_of_le q h le_rfl)

lemma acc_le {X} (h : p.bot ≤ X) (ht : ∀ q ∈ S, p.tip w z q ≤ X) :
    p.acc w z S ≤ X :=
  sup_le h (iSup₂_le ht)

lemma acc_mono (h : S ⊆ R) : p.acc w z S ≤ p.acc w z R :=
  p.acc_le w z (p.bot_le_acc w z) fun _ hq => p.tip_le_acc w z (h hq)

lemma acc_union (S R) : p.acc w z (S ∪ R) = p.acc w z S ⊔ p.acc w z R := by
  apply le_antisymm
  · refine p.acc_le w z (le_sup_of_le_left (p.bot_le_acc w z)) ?_
    rintro q (h|h)
    · exact le_sup_of_le_left (p.tip_le_acc w z h)
    · exact le_sup_of_le_right (p.tip_le_acc w z h)
  · exact sup_le (p.acc_mono w z Set.subset_union_left) (p.acc_mono w z Set.subset_union_right)

lemma acc_insert (q S) : p.acc w z (insert q S) = p.acc w z S ⊔ p.tip w z q := by
  apply le_antisymm
  · refine p.acc_le w z (le_sup_of_le_left (p.bot_le_acc w z)) ?_
    rintro v (rfl|h)
    · exact le_sup_right
    · exact le_sup_of_le_left (p.tip_le_acc w z h)
  · exact sup_le (p.acc_mono w z (Set.subset_insert ..)) (p.tip_le_acc w z (Or.inl rfl))

lemma acc_iUnion {ι : Sort*} (s : ι → Set (Dot g n a)) :
    p.acc w z (⋃ i, s i) = p.bot ⊔ ⨆ i, p.acc w z (s i) := by
  apply le_antisymm
  · refine p.acc_le w z le_sup_left fun v h => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact le_sup_of_le_right (le_iSup_of_le i (p.tip_le_acc w z hi))
  · exact sup_le (p.bot_le_acc w z)
      (iSup_le fun i => p.acc_mono w z (Set.subset_iUnion _ i))

variable [Ranked L]

def defect (S : Set (Dot g n a)) : ℝ :=
  p.width * z.unit * S.ncard - (rk (p.acc w z S) - rk p.bot)

structure Tight (S : Set (Dot g n a)) : Prop where
  down : Down S
  full : p.defect w z S ≤ 0

lemma tight_iff (h : Down S) :
    p.Tight w z S ↔
      p.width * z.unit * S.ncard ≤ rk (p.acc w z S) - rk p.bot :=
  ⟨fun e => sub_nonpos.mp e.full, fun e => ⟨h, sub_nonpos.mpr e⟩⟩

namespace OK

variable {p w z} (hp : p.OK w a)
include hp

lemma acc_le_top : p.acc w z S ≤ p.top :=
  p.acc_le w z p.le fun _ _ => (hp.piece_le ..).trans le_sup_right

variable [CutOK L] (hz : z.OK w.c)
include hz

lemma acc_stripe (l x) {j} (hj : j ≤ M g n) :
    p.acc w z ((Stamp.stripe x j).dots l) = p.bot ⊔ p.strip w z l x j := by
  apply le_antisymm
  · refine p.acc_le w z le_sup_left ?_
    rintro ⟨ℓ, y, k⟩ h
    simp only [Stamp.mem_dots, Stamp.mem_stripe] at h
    obtain ⟨rfl,rfl,hk⟩ := h
    exact le_sup_of_le_right (hp.strip_mono hz _ _ hj hk)
  · refine sup_le (p.bot_le_acc w z) ?_
    cases j with
    | zero => exact (hp.strip_zero hz l x).trans (p.bot_le_acc w z)
    | succ j =>
      apply p.tip_le_acc w z (q := (l, x, ⟨j, hj⟩))
      simp

lemma piece_split {i j k y : ℕ}
    (h : (Stamp.mk i j y : Stamp g n a).OK) (h' : (Stamp.mk j k y : Stamp g n a).OK)
    (l : Lab g n a) :
    p.piece w l (z.shape ⟨i,k,y⟩) =
      p.piece w l (z.shape ⟨i,j,y⟩) ⊔ p.piece w l (z.shape ⟨j,k,y⟩) := by
  cases a using Fin.cases
  · exact hp.world.rect_split l (hz.rect h) (hz.rect h')
  · exact (sup_idem ..).symm

lemma acc_stamp {s : Stamp g n a} (hs : s.OK) (l) :
    p.acc w z (s.dots l) = p.bot ⊔ p.piece w l (z.shape s) := by
  obtain ⟨i,k,y⟩ := s
  induction k with
  | zero => exact (Nat.not_lt_zero _ hs.lt).elim
  | succ j ih =>
    have hru : j < cols g n a := hs.right
    have hlu : i ≤ j := Nat.lt_succ_iff.mp hs.lt
    rcases hlu.eq_or_lt with rfl|hlt
    · exact hp.acc_stripe hz l ⟨_, hru⟩ hs.top
    have h : (Stamp.mk i j y : Stamp g n a).OK := ⟨hlt, hru.le, hs.top⟩
    have h' : (Stamp.mk j j.succ y : Stamp g n a).OK := Stamp.stripe_ok ⟨j,hru⟩ hs.top
    have he :
        p.acc w z ((Stamp.mk j j.succ y).dots l) =
          p.bot ⊔ p.piece w l (z.shape ⟨j,j.succ,y⟩) :=
      hp.acc_stripe hz l ⟨j,hru⟩ hs.top
    rw [Stamp.split hlu (Nat.le_succ _), acc_union, ih h, he,
      hp.piece_split hz h h', sup_sup_sup_comm, sup_idem]

lemma acc_prev (h : Ready S q) : p.prev w z q ≤ p.acc w z S := by
  have hs : (Stamp.stripe q.2.1 q.2.2.val).dots q.1 ⊆ S := by
    rintro ⟨l,x,y⟩ he
    simp only [Stamp.mem_dots, Stamp.mem_stripe] at he
    obtain ⟨rfl,rfl,hy⟩ := he
    exact h.earlier hy
  refine le_trans ?_ (p.acc_mono w z hs)
  rw [hp.acc_stripe hz _ _ q.2.2.isLt.le]
  exact le_sup_right

lemma forward_top (h : Ready S q) :
    (p.forward w z S q).top = p.acc w z (insert q S) := by
  rw [forward, hp.focus_forward hz (hp.acc_prev hz h), acc_insert]

lemma defect_insert (h : Ready S q) : p.defect w z S ≤ p.defect w z (insert q S) := by
  have he := gap_anti_right (sup_le (hp.acc_prev hz h) (p.bot_le_acc w z)) (p.tip w z q)
  rw [gap_eq, sup_comm, ← acc_insert, gap_eq, ← sup_assoc,
    sup_eq_left.mpr (hp.prev_le_tip hz q)] at he
  have hgap := hp.tip_gap hz q
  rw [gap_eq, gap_eq] at hgap
  rw [defect, defect, Set.ncard_insert_of_notMem h.notMem, Nat.cast_add, Nat.cast_one]
  linarith only [he, hgap]

lemma defect_mono (hs : Down S) (hr : Down R) (h : S ⊆ R) :
    p.defect w z S ≤ p.defect w z R := by
  induction hN : R.ncard - S.ncard using Nat.strong_induction_on generalizing S with
  | _ N ih =>
    by_cases h' : R ⊆ S
    · rw [Set.Subset.antisymm h h']
    obtain ⟨v, hv, he⟩ := hs.next hr (Set.sdiff_nonempty.mpr h')
    have hsub := Set.insert_subset hv h
    refine (hp.defect_insert hz he).trans (ih _ ?_ he.insert hsub rfl)
    have hn := Set.ncard_le_ncard hsub
    have := Set.ncard_insert_of_notMem he.notMem
    omega

lemma sub_tight (hr : p.Tight w z R) (hs : Down S) (h : S ⊆ R) :
    p.Tight w z S :=
  ⟨hs, (hp.defect_mono hz hs hr.down h).trans hr.full⟩

lemma tight_rank (hs : p.Tight w z S) :
    rk (p.acc w z S) = p.width * z.unit * S.ncard + rk p.bot := by
  have h₁ := hp.defect_mono hz down_empty hs.down (Set.empty_subset _)
  simp only [defect, Set.ncard_empty, Nat.cast_zero, mul_zero, acc_empty, sub_self] at h₁
  have h₂ := hs.full
  rw [defect] at h₂
  linarith only [h₁,h₂]

lemma forward_step (hr : p.Tight w z R) (h : Ready S q) (hq : q ∈ R) (hs : S ⊆ R) :
    p.Step w z q (p.forward w z S q) := by
  refine hp.step hz (p.bot_le_acc w z) hp.acc_le_top (fun _ => hp.acc_prev hz h) ?_
  change (p.forward w z S q).width = _
  rw [width, hp.forward_top hz h, forward_bot,
    hp.tight_rank hz (hp.sub_tight hz hr h.insert (Set.insert_subset hq hs)),
    hp.tight_rank hz (hp.sub_tight hz hr h.down hs),
    Set.ncard_insert_of_notMem h.notMem, Nat.cast_add, Nat.cast_one]
  ring

end OK
end OAI.NumberTheory.Langlands.Search.Tile.Tube
