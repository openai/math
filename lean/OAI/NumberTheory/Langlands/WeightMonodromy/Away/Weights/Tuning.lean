module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Schedule.ScheduleValid
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Connection

/-!
# Tuning the incidence board for weight bands

A schedule sufficiently late, with tolerance. We use label-unrestricted meshes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Real Finset Filter Timing Incidence

namespace Timing

def sizing (T : ℝ) : Scale := ⟨R T, τ T, width T, degree T⟩

lemma sized : ∀ᶠ T in atTop, (sizing T).Valid := by
  filter_upwards [
    R_tendsto.eventually (eventually_ge_atTop (2^100)),
    covers (1/8) 0,
    covers (-(1/8)) 0,
    covers (1/20) 0,
    (τ_exp.mul (R_exp.pow 5)).le (Rate.const tendsto_id zero_lt_one) (by norm_num)
    ] with T ht a b c d
  refine ⟨ht, exp_le_exp.mpr ?_, d, exp_le_exp.mpr ?_, exp_le_exp.mpr ?_, ?_, ?_⟩
  all_goals simp only [sizing, degree, width, ← exp_neg, exp_le_exp]; linarith

end Timing

structure Tuned (s : Schedule) (T ε : ℝ) : Prop where
  valid : s.Valid T
  tol : 0 < ε
  layers : s.Layers (min 1 (ε/56)) T
  fit : (sizing T).Valid
  span : exp (2*s.L) ≤ R T
  count : s.n + s.n + s.n * (s.d+1 : ℝ) + 1 ≤ R T
  accurate : 6 * (sizing T).ε ≤ ((scale T : ℝ)^16)⁻¹

lemma Schedule.tuned (s : Schedule) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, Tuned s T ε := by
  filter_upwards [s.eventual, s.eventually_layers (by positivity : 0 < min 1 (ε/56)),
    sized, R_tendsto.eventually
      (eventually_ge_atTop (exp (2*s.L))),
      R_tendsto.eventually (eventually_ge_atTop (s.n + s.n + s.n * (s.d+1 : ℝ) + 1)),
      accurate 6 200 (by norm_num)]
  exact fun _ a b c d f g => ⟨a,he,b,c,d,f,g⟩

structure Tuning extends Schedule where
  T : ℝ
  ε : ℝ
  tuned : Tuned toSchedule T ε

namespace Tuning

variable (s : Tuning)

abbrev size := sizing s.T
lemma vol : s.size.vol = 1 := Timing.unit s.T

def board : Board where
  R := R s.T
  marks := insert (-s.L) (((univ.image fun i => s.x s.T i - 2*s.L) ∪
    univ.image (s.x s.T)) ∪ univ.image (s.y s.T))

lemma large : 1 ≤ R s.T := le_trans (by norm_num) s.tuned.fit.large

lemma modest : s.board.Modest := by
  have e := s.large
  refine ⟨e, show 10 * R s.T ≤ 20 * R s.T by linarith, ?_⟩
  have c : s.board.marks.card ≤ s.n+s.n+s.n*(s.d+1)+1 := by
    have f {α : Type} [Fintype α] (g : α → ℝ) :
        (univ.image g).card ≤ Fintype.card α :=
      card_image_le.trans_eq (card_univ)
    simp only [board]
    refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
    refine (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add ?_ ?_)) ?_)
    all_goals refine (f _).trans ?_
    all_goals simp [Schedule.Row, Schedule.ID, BandID]
  calc
    (s.board.marks.card : ℝ)
      ≤ s.n+s.n+s.n*(s.d+1)+1 := by exact_mod_cast c
    _ ≤ R s.T := s.tuned.count
    _ ≤ exp (20*R s.T) := by linarith [add_one_le_exp (20*R s.T)]

def stencil : Seg := ⟨-s.L,0⟩

lemma stencil_lo : -(2*s.board.R) ≤ s.stencil.lo := by
  change -(2*R s.T) ≤ -s.L
  linarith [s.tuned.span, add_one_le_exp (2*s.L), s.large]

lemma stencil_hi : s.stencil.hi ≤ 2*s.board.R :=
  show 0 ≤ 2*R s.T by linarith [s.large]

lemma mark_stencil : s.board.Marks s.stencil := by
  simp only [Board.Marks, Seg.endpoints, insert_subset_iff, singleton_subset_iff]
  exact ⟨s.board.marks_coarse (mem_insert_self _ _), s.board.zero_coarse⟩

lemma mark_shift (b : s.ID) : s.y s.T b ∈ s.board.coarseCuts := by
  apply s.board.marks_coarse
  exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

variable (G : Type) [Fintype G]

def low (i : s.Row) : Side G where
  I := ⟨s.x s.T i - 2*s.L, s.x s.T i⟩
  S := univ

def high (b : s.ID) : Side G where
  I := ⟨s.y s.T b - s.L, s.y s.T b⟩
  S := univ

lemma mark_low (i : s.Row) : s.board.Marks (s.low G i).I := by
  apply s.board.marks_of_subset
  simp only [Seg.endpoints, low, board, insert_subset_iff, singleton_subset_iff]
  constructor
  all_goals apply mem_insert_of_mem; apply mem_union_left
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))

lemma shift (b : s.ID) : (s.high G b).I = s.stencil.shift (s.y s.T b) := by
  simp [high, stencil, Seg.shift, sub_eq_add_neg, add_comm]

def Q (i : s.Row) := s.board.low (s.low G i)
def coarse (i : s.Row) := s.board.coarse (s.low G i)

def group (i : s.Row) : (s.Q G i).Vert → (s.coarse G i).Vert :=
  s.board.group (s.low G i)

def U (b : s.ID) := s.board.highAt (s.high G b) s.stencil (s.y s.T b)

lemma span (b : s.ID) : (s.U G b).I.span = s.L :=
  sub_sub_cancel _ _

lemma disjoint {i j : s.Row} (h : i ≠ j) :
    Disjoint (s.Q G i).region (s.Q G j).region := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm ((not_lt.mp hij).lt_of_ne h.symm)).symm
  rw [Set.disjoint_left]
  intro z hi hj
  exact (hj.1.2.trans_le ((s.tuned.valid.low_gap i j hij).trans hi.1.1)).false

variable [Nonempty G]

lemma density (I : Seg) : (Side.mk I (univ : Finset G)).density = 1 := by
  simp [Side.density, Nat.card_eq_fintype_card, (Fintype.card_pos (α:=G)).ne']

lemma lowOrd (i : s.Row) :
    (s.low G i).lowOrd s.size.d = s.w s.T i := by
  rw [Side.lowOrd, Side.vert, low, density, mul_one]; rfl

lemma horiz (b : s.ID) : (s.U G b).horiz = s.L := by
  rw [Side.horiz, span, show (s.U G b).density = 1 from density G _, mul_one]

lemma highOrd (b : s.ID) : (s.high G b).highOrd s.size.H = s.u s.T := by
  rw [Side.highOrd, show (s.high G b).horiz = s.L from s.horiz G b]; rfl

lemma lowFit (i : s.Row) : s.size.Low (s.low G i) where
  pos := sub_lt_self _ (by linarith [s.hL])
  labels := univ_nonempty
  lo := s.tuned.valid.xlo i
  hi := s.tuned.valid.xhi i
  span := by
    rw [show (s.low G i).I.span = 2*s.L from sub_sub_cancel _ _]
    exact s.tuned.span
  fit := by
    rw [lowOrd, vol, mul_one]
    exact s.tuned.valid.low i

lemma highFit (b : s.ID) : s.size.High (s.high G b) where
  pos := sub_lt_self _ s.hL
  labels := univ_nonempty
  lo := s.tuned.valid.ylo b
  hi := s.tuned.valid.yhi b
  fit := by
    rw [highOrd, vol, mul_one]
    exact s.tuned.valid.high b

lemma strong (i : s.Row) (b : s.ID) :
    s.size.Strong (s.low G i) (s.high G b) := by
  rw [Scale.Strong, highOrd, vol, mul_one, lowOrd]
  exact s.tuned.valid.strong i b

lemma good (b : s.ID) : (s.U G b).Good :=
  s.board.highAt_good (s.shift G b) (s.highFit G b).toGood

omit [Nonempty G] in
lemma quality (b : s.ID) : (s.U G b).Quality s.size.R (1/16) := by
  have f := s.modest.highAt le_rfl (s.shift G b) s.stencil_lo s.stencil_hi
  refine ⟨f.partition, fun i => (f.fine i).trans ?_, f.count⟩
  rw [neg_mul, exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have : 2^100 ≤ s.board.R := s.tuned.fit.large
  linarith [add_one_le_exp (4*s.board.R)]

variable {G} {V : Type} [Fintype V] {P : Route V G}

lemma connect (hp : P.Ranged) (e : P.toScale = s.size) (i : s.Row) (b : s.ID) :
    P.StrongConnection (s.Q G i) (s.U G b) (s.group G i) :=
  s.modest.strongAt (congrArg Scale.R e.symm) hp
    (e.symm ▸ s.lowFit G i) (e.symm ▸ s.highFit G b) (e.symm ▸ s.strong G i b)
    (s.shift G b) s.stencil_lo s.stencil_hi (s.mark_low G i) s.mark_stencil (s.mark_shift b)

end Tuning

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
