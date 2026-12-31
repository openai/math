module

public import OAI.Tactic.SAT.Check.Vector

/-! # Segmented vectors -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

namespace Vec

variable {n m : Nat}

def rank (s : Mask n) (i : Nat) := Vertical.rank s.raw i

/-- Segment number (mask indicates segment starts). -/
def group (s : Mask n) (i : Nat) := s.rank (i+1) - 1

/-- Well-formed segmentation into `m` segments. -/
structure Seg (s : Mask n) (m : Nat) : Prop where
  first : 0 < n → s.read 0
  rank_eq : s.rank n = m

def checkSeg (s : Mask n) (m : Nat) : Bool :=
  (Nat.beq n 0 || Vertical.odd s.raw) && Nat.beq s.count m

def ends (s : Mask n) : Mask n :=
  s.next.or (initial n (n-1)).not

/-- Compose segmentations. -/
def compose (s : Mask n) (t : Mask m) : Mask n :=
  s.and ⟨Vertical.pdep n m 1 s.raw t.raw⟩

variable {i j u : Nat} {s : Mask n}

theorem rank_zero : s.rank 0 = 0 := Vertical.rank_zero _

theorem rank_add (h : s.read i) : s.rank (i+1) = s.rank i + 1 := by
  rw [read_mask] at h
  simp only [rank, Vertical.rank_succ, h]
  rfl

theorem rank_flat (h : ¬ s.read i) : s.rank (i+1) = s.rank i := by
  rw [read_mask] at h
  have h := Bool.eq_false_iff.mpr h
  simp only [rank, Vertical.rank_succ, h]
  rfl

theorem rank_mono (s : Mask n) (h : i ≤ j) : s.rank i ≤ s.rank j :=
  Vertical.rank_mono _ h

theorem rank_inc (h : s.read i) (h' : i < j) : s.rank i < s.rank j :=
  Vertical.rank_lt h' (read_mask ▸ h)

theorem rank_inj (hi : s.read i) (hj : s.read j) (h : s.rank i = s.rank j) : i = j :=
  Vertical.rank_inj (read_mask ▸ hi) (read_mask ▸ hj) h

theorem count_eq : s.count = s.rank n := Vertical.count_eq ..

theorem rank_lt (hi : i < n) (hs : s.read i) : s.rank i < s.count :=
  count_eq.symm ▸ rank_inc hs hi

theorem rank_surj (hu : u < s.count) : ∃ i, i < n ∧ s.read i ∧ s.rank i = u := by
  simp only [read_mask]
  rw [count_eq] at hu
  exact Vertical.rank_surj hu

theorem read_keep {α : Type} [Codec α] {x : Vec n α} (hi : i < n)
    (hs : s.read i) (hm : s.rank i < m) :
    (x.keep s m).read (s.rank i) = x.read i :=
  congrArg Codec.decode (Vertical.lane_pext hi (read_mask ▸ hs) hm)

/-! ## Segments -/

theorem of_checkSeg (h : s.checkSeg m) : s.Seg m := by
  simp only [checkSeg, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, count_eq,
    Vertical.odd_eq, ← read_mask] at h
  exact ⟨fun hn => h.1.resolve_left (by omega), h.2⟩

theorem read_ends (hi : i < n) :
    s.ends.read i ↔ s.read (i+1) ∨ i+1 = n := by
  rw [ends, read_or, read_next, read_not hi, read_initial,
    show (¬ i < n-1) = (i+1 = n) by exact propext (by omega)]

theorem group_mono (s : Mask n) (h : i ≤ j) : s.group i ≤ s.group j :=
  Nat.sub_le_sub_right (s.rank_mono (Nat.succ_le_succ h)) 1

theorem group_start (h : s.read i) : s.group i = s.rank i := by
  rw [group, rank_add h, Nat.add_sub_cancel]

namespace Seg

variable (hs : s.Seg m)
include hs

theorem rank_group (hi : i < n) :
    s.rank (i+1) = s.group i + 1 := by
  have := rank_inc (hs.first (by omega)) (show 0 < i+1 by omega)
  unfold group
  omega

theorem lt (hi : i < n) : s.group i < m := by
  rw [← hs.rank_eq]
  change s.group i + 1 ≤ _
  rw [← hs.rank_group hi]
  exact s.rank_mono hi

theorem not_start (hi : i < n) :
    ¬ s.read i ↔ 0 < i ∧ s.group (i-1) = s.group i := by
  cases i with
  | zero => simp [hs.first hi]
  | succ i =>
    rw [Nat.add_sub_cancel]
    have := hs.rank_group (show i < n by omega)
    have := hs.rank_group hi
    constructor
    · intro h
      have := rank_flat h
      omega
    · intro h h'
      have := rank_add h'
      omega

theorem not_end (hi : i < n) :
    ¬ s.ends.read i ↔ i+1 < n ∧ s.group (i+1) = s.group i := by
  rw [read_ends hi, not_or]
  by_cases h : i+1 < n
  · rw [hs.not_start h, Nat.add_sub_cancel]
    omega
  · omega

theorem inside (hj : j < n) (he : s.group i = s.group j) (h : i < j) :
    (¬ s.ends.read i) ∧ (¬ s.read j) := by
  rw [hs.not_end (by omega), hs.not_start hj]
  have := s.group_mono (show i ≤ i+1 by omega)
  have := s.group_mono (show i+1 ≤ j by omega)
  have := s.group_mono (show i ≤ j-1 by omega)
  have := s.group_mono (show j-1 ≤ j by omega)
  omega

theorem count : s.count = m :=
  count_eq.trans hs.rank_eq

theorem start_exists (hu : u < m) :
    ∃ i, i < n ∧ s.read i ∧ s.rank i = u :=
  rank_surj (by rw [hs.count]; exact hu)

end Seg

/-! ## Segment intervals -/

/-- Offset of segment `u`, or end of vector if out of bounds. -/
noncomputable def offset (s : Mask n) (u : Nat) :=
  if h : u < s.count then Classical.choose (rank_surj h) else n

namespace Seg

variable (hs : s.Seg m)
include hs

theorem offset_spec (hu : u < m) :
    s.offset u < n ∧ s.read (s.offset u) ∧ s.rank (s.offset u) = u := by
  rw [← hs.count] at hu
  unfold offset
  rw [dite_eq_left hu]
  exact Classical.choose_spec (rank_surj hu)

theorem offset_last : s.offset m = n := by
  rw [offset, dite_eq_right (by rw [hs.count]; omega)]

theorem offset_le (hu : u ≤ m) : s.offset u ≤ n := by
  rcases Nat.lt_or_eq_of_le hu with h | rfl
  · exact Nat.le_of_lt (hs.offset_spec h).1
  · exact Nat.le_of_eq hs.offset_last

theorem lt_offset (hu : u ≤ m) : i < s.offset u ↔ i < n ∧ s.group i < u := by
  rcases Nat.lt_or_eq_of_le hu with h | rfl
  · obtain ⟨ho, ho', hr⟩ := hs.offset_spec h
    constructor
    · intro hi
      have hn := Nat.lt_trans hi ho
      have := s.rank_mono (show i+1 ≤ s.offset u from hi)
      have := hs.rank_group hn
      omega
    · intro hi
      apply Nat.lt_of_not_ge
      intro hg
      have := s.group_mono hg
      rw [group_start ho'] at this
      omega
  · rw [hs.offset_last]
    exact ⟨fun hi => ⟨hi, hs.lt hi⟩, And.left⟩

theorem interval (hu : u < m) :
    (i < n ∧ s.group i = u) ↔ s.offset u ≤ i ∧ i < s.offset (u+1) := by
  rw [← Nat.not_lt, hs.lt_offset (Nat.le_of_lt hu), hs.lt_offset (by omega)]
  omega

theorem gap (hu : u < m) : s.offset u < s.offset (u+1) := by
  obtain ⟨hi, hi', hr⟩ := hs.offset_spec hu
  exact ((hs.interval hu).mp ⟨hi, (group_start hi').trans hr⟩).2

theorem end_exists (hu : u < m) :
    ∃ i, i < n ∧ s.group i = u ∧ s.ends.read i := by
  let i := s.offset (u+1) - 1
  have h : i + 1 = s.offset (u+1) := by unfold i; have := hs.gap hu; omega
  obtain ⟨hi, hg⟩ := (hs.interval (i := i) hu).mpr (by have := hs.gap hu; omega)
  refine ⟨i, hi, hg, Classical.byContradiction fun he => ?_⟩
  obtain ⟨hi', hg'⟩ := (hs.not_end hi).mp he
  have := (hs.interval hu).mp ⟨hi', hg'.trans hg⟩
  omega

end Seg

/-! ## Concatenation -/

private theorem rank_succ :
    s.rank (i+1) = s.rank i + (s.read i).toNat := by
  rw [read_mask]
  exact Vertical.rank_succ ..

theorem rank_congr {t : Mask m} (h : ∀ j, j < i → s.read j = t.read j) :
    s.rank i = t.rank i := by
  induction i with
  | zero => rw [rank_zero, rank_zero]
  | succ i ih =>
    rw [rank_succ, rank_succ, ih (fun j hj => h j (by omega)), h i (by omega)]

variable {t : Mask m}

theorem group_cat_left (hi : i < n) :
    (s.cat t).group i = s.group i := by
  unfold group
  rw [rank_congr (t := s) (fun _ hj => read_cat_left (by omega))]

private theorem rank_cat_right (hi : i ≤ m) :
    (s.cat t).rank (n+i) = s.rank n + t.rank i := by
  induction i with
  | zero =>
    rw [rank_zero, Nat.add_zero, Nat.add_zero]
    exact rank_congr fun _ hj => read_cat_left hj
  | succ i ih =>
    rw [← Nat.add_assoc, rank_succ, ih (by omega),
      read_cat_right (by omega), rank_succ, Nat.add_assoc]

theorem group_cat_right {a b : Nat} (hs : s.Seg a) (ht : t.Seg b) (hi : i < m) :
    (s.cat t).group (n+i) = a + t.group i := by
  rw [group, Nat.add_assoc, rank_cat_right hi, hs.rank_eq, ht.rank_group hi]
  omega

theorem Seg.cat {a b : Nat} (hs : s.Seg a) (ht : t.Seg b) :
    (s.cat t).Seg (a+b) where
  first hn := by
    cases n with
    | zero =>
      change (s.cat t).read (0+0) = true
      rw [read_cat_right (by omega)]
      exact ht.first (by omega)
    | succ =>
      rw [read_cat_left (by omega)]
      exact hs.first (by omega)
  rank_eq := by rw [rank_cat_right (Nat.le_refl m), hs.rank_eq, ht.rank_eq]

/-! ## Broadcast along segments -/

variable {α : Type} [Codec α]

private theorem lane_scatter {w x : Nat} (hs : s.count = m)
    (hi : i < n) (hs' : s.read i) :
    lane n w (Vertical.pdep n m w s.raw x) i = lane m w x (s.rank i) := by
  have h := rank_lt hi hs'
  rw [hs] at h
  exact Vertical.lane_pdep hi (read_mask ▸ hs') h

theorem read_expand {x : Vec m α} (hs : s.Seg m) (hi : i < n) :
    (x.expand s).read i = x.read (s.group i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : s.read i
    · rw [group_start h]
      apply congrArg Codec.decode
      rw [expand]
      exact (Vertical.lane_fill hi (read_mask ▸ h)).trans (lane_scatter hs.count hi h)
    · obtain ⟨hi0, hg⟩ := (hs.not_start hi).mp h
      cases i with
      | zero => omega
      | succ i =>
        rw [Nat.add_sub_cancel] at hg
        rw [← hg, ← ih i (by omega) (by omega)]
        rw [read_mask] at h
        exact congrArg Codec.decode (Vertical.lane_fill_next hi (Bool.eq_false_iff.mpr h))

private theorem read_compose (hs : s.count = m) (hi : i < n) :
    (s.compose t).read i ↔ s.read i ∧ t.read (s.rank i) := by
  rw [compose, read_and]
  refine and_congr_right fun h => ?_
  have he := lane_scatter (w := 1) (x := t.raw) hs hi h
  exact Bool.eq_iff_iff.mp (congrArg Codec.decode he)

private theorem rank_compose (hs : s.count = m) (hi : i ≤ n) :
    (s.compose t).rank i = t.rank (s.rank i) := by
  induction i with
  | zero => rw [rank_zero, rank_zero, rank_zero]
  | succ i ih =>
    specialize ih (by omega)
    by_cases h : s.read i
    · have h' : (s.compose t).read i = t.read (s.rank i) := by
        apply Bool.eq_iff_iff.mpr
        rw [read_compose hs hi, and_iff_right h]
      rw [rank_succ, ih, rank_add h, rank_succ, h']
    · have h' : ¬ (s.compose t).read i :=
        fun h' => h ((read_compose hs hi).mp h').1
      rw [rank_flat h', rank_flat h, ih]

theorem Seg.compose {a : Nat} (hs : s.Seg m) (ht : t.Seg a) :
    (s.compose t).Seg a where
  first hn := by
    rw [read_compose hs.count hn, rank_zero]
    exact ⟨hs.first hn, ht.first (by have := hs.lt hn; omega)⟩
  rank_eq := by rw [rank_compose hs.count (Nat.le_refl _), hs.rank_eq, ht.rank_eq]

theorem group_compose (hs : s.Seg m) (hi : i < n) :
    (s.compose t).group i = t.group (s.group i) := by
  rw [group, rank_compose hs.count hi, hs.rank_group hi]
  rfl

/-! ## Filtering by segment -/

variable {z : Nat}

/-- Select segments of `s` by mask `t`.
`p` is the mask of selected lanes; `r` is the resulting
segmentation (start bits at retained lanes). -/
structure Selection (s : Mask n) (t : Mask m) (p : Mask n) (r : Mask z) : Prop where
  seg : s.Seg m
  count : p.count = z
  mem {i : Nat} (hi : i < n) : p.read i ↔ t.read (s.group i)
  keep {i : Nat} (hi : i < n) (hp : p.read i) : r.read (p.rank i) = s.read i

namespace Selection

variable {p : Mask n} {r : Mask z} (h : Selection s t p r)
include h

/-- The rank square commutes: `p` then `r`, or `s` then `t`,
both count selected segment starts. -/
private theorem square (hi : i ≤ n) :
    r.rank (p.rank i) = t.rank (s.rank i) := by
  rw [← rank_compose h.count hi, ← rank_compose h.seg.count hi]
  refine rank_congr fun j hj => Bool.eq_iff_iff.mpr ?_
  have hj := Nat.lt_of_lt_of_le hj hi
  rw [read_compose h.count hj, read_compose h.seg.count hj,
    and_congr_right (fun hp => Bool.eq_iff_iff.mp (h.keep hj hp)),
    and_comm, h.mem hj]
  exact and_congr_right fun hs => by rw [group_start hs]

private theorem square_add (hi : i < n) (hp : p.read i) :
    r.rank (p.rank i + 1) = t.rank (s.group i) + 1 := by
  rw [← rank_add hp, h.square hi, h.seg.rank_group hi, rank_add ((h.mem hi).mp hp)]

theorem group (hi : i < n) (hp : p.read i) :
    r.group (p.rank i) = t.rank (s.group i) := by
  rw [Vec.group, h.square_add hi hp, Nat.add_sub_cancel]

theorem output : r.Seg t.count where
  first hz := by
    obtain ⟨i, hi, hp, h0⟩ := rank_surj (show 0 < p.count by rw [h.count]; exact hz)
    apply Classical.byContradiction
    intro hf
    have := h.square_add hi hp
    rw [h0, rank_flat hf, rank_zero] at this
    omega
  rank_eq := by
    have := h.square (Nat.le_refl n)
    rw [← count_eq, h.count, h.seg.rank_eq] at this
    exact this.trans count_eq.symm

end Selection

private theorem edge_rank (hs : s.Seg m) (hi : i < n) :
    s.not.rank (i+1) = s.ends.not.rank i := by
  induction i with
  | zero =>
    rw [rank_flat (fun h => (read_not hi).mp h (hs.first hi)), rank_zero, rank_zero]
  | succ i ih =>
    have hi' : i < n := by omega
    have h : s.not.read (i+1) = s.ends.not.read i := by
      apply Bool.eq_iff_iff.mpr
      rw [read_not hi, read_not hi', read_ends hi', or_iff_left (by omega)]
    rw [rank_succ, ih hi', h, rank_succ (s := s.ends.not) (i := i)]

/-- If the rank of `i` among non-ends equals the rank of `j` among
non-starts, those lanes are adjacent. -/
theorem adjacent_of_rank (hs : s.Seg m) (hi : i < n)
    (hl : s.ends.not.read i) (hr : s.not.read j)
    (h : s.ends.not.rank i = s.not.rank j) :
    i+1 = j := by
  rw [← edge_rank hs hi] at h
  refine rank_inj ?_ hr h
  rw [read_not hi, read_ends hi, not_or] at hl
  rcases hl with ⟨ha, hb⟩
  exact (read_not (by omega)).mpr ha

end Vec

end OAI.Tactic.SAT.Check
