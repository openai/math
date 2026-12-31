module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store.LocalAPI
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# A chart around all the roots
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store

open ArithmeticGeometry.Langlands

open LExt Transport

variable {p : ℕ} [Fact p.Prime]
variable {K : LExt p}

/-- A chart suitable for a cluster with cutoff c
(the store offers certified root comparison at cutoff c₀). -/
structure Window (ch : Chart p) (c₀ c H : ℝ) (π : K)
    (low high : Gauge p) (D : ℝ) : Prop extends ch.Good low high where
  radius : ∀ x ∈ ch.dom, x 0 = pRad p (K.ht 1)
  close : ∀ x y, ch.In x → ch.In y → Deep p (x - y) (K.ht H) →
    high.Near (ch.mv x) (ch.mv y)
  root : ∀ g ∈ cut p c, ∀ z, K.Root π g z →
    ch.AtRoot c₀ low high g z
  tube : ∀ g ∈ cut p c, ∀ z, K.Root π g z →
    ∀ x : BLine (F p), x z ≤ pRad p (K.ht c) → x ∈ ch.dom
  pay : ∀ g ∈ cut p c, ∀ z, K.Root π g z →
    ∀ b, c ≤ b → b ≤ H → ∀ w, ch.In w → Deep p (w - z) (K.ht b) →
      ch.Contact w (min D b)

lemma cut_mono : Antitone (cut p) :=
  fun _ _ h ↦ AbsGal.upperPlus_antitone _ (sub_le_sub_right h 1)

def Gauge.Covered (low : Gauge p) (K : LExt p) (b : ℝ) : Prop :=
  ∀ s : Center K, ∀ x ∈ low.samples, Control s x.val low.accuracy b

variable [Theory p]

lemma Gauge.eventually_covered (low : Gauge p) :
    ∃ B, ∀ᶠ K in atTop, ∀ b ≥ B, low.Covered K b := eventual_tests _ _

lemma near_center (s : Center K) {c} (hc : 0 ≤ c) (ht : K.ht c ≤ 1)
    {g} (hg : g ∈ cut p c) {z} (hz : K.Root s.π g z) :
    Deep p (z - s.t) (K.ht c) := by
  have iz := (K.depth_root s.unif hz).deep.mono (K.ht_nonneg zero_le_one)
  rw [sharp_deep iz s.integral ht, s.eq, K.root_eq hz, ← map_sub, Deep, K.norm_inc]
  have hi := K.proj_mem hg
  by_cases h : K.proj g = 1
  · rw [h, AlgEquiv.one_apply, sub_self]
    exact deep_zero
  · exact (K.depth_disp s.unif (K.tail_anti hc hi) h).deep.mono
      (((K.mem_tail_contact hc h).mp hi).le)

lemma window (moves : HasMoves p)
    {c₀ a c H D : ℝ} (ha : 1 < a) (hac : a < c) (hH : c ≤ H) (h₀ : c₀ ≤ c)
    (ht : K.ht H ≤ 1)
    {low high : Gauge p} (l : low.Covered K a) (h : high.Covered K H)
    (d : ∀ s : Center K, Defect s D)
    {π : K} (hπ : IsUnif π) :
    ∃ ch, Window ch c₀ c H π low high D := by
  obtain ⟨s, rfl⟩ := center_exists hπ
  have hc : 0 ≤ c := zero_le_one.trans (ha.trans hac).le
  have htc := (K.ht_strict.monotone hH).trans ht
  have hta := (K.ht_strict hac).le.trans htc
  let dom := {x : BLine (F p) | x s.t < pRad p (K.ht a)}
  have radius (x : BLine (F p)) (hx : x ∈ dom) : x 0 = ‖s.t‖ := by
    have : x s.t < ‖s.t‖ :=
      lt_trans hx (by rw [s.depth.norm_eq]; exact pRad_strictAnti p (K.ht_strict ha))
    rw [← dist_zero_right] at this ⊢
    exact BLine.eval_of_lt_dist this
  have mv (z : F p) (hz : BLine.pt z ∈ dom) :
      ∃ j, IsMove j ∧ j s.t = z :=
    moves K s z (by simpa [BLine.pt_apply] using radius _ hz)
  let : Nonempty (Subst p) := ⟨RingHom.id _⟩
  choose! j jm je using mv
  have near (z : F p) (hz : BLine.pt z ∈ dom) : low.Near (j z) (RingHom.id _) := by
    intro x hx
    apply (l s x hx).close hta _ _ (jm _ hz) isMove_id
    rw [je _ hz, RingHom.id_apply, Deep, ← dist_eq_norm]
    exact le_of_lt hz
  have tube (g) (hg : g ∈ cut p c) (z) (hz : K.Root s.π g z)
      (x : BLine (F p)) (hx : x z ≤ pRad p (K.ht c)) : x ∈ dom := by
    have k := near_center s hc htc hg hz
    rw [Deep, ← dist_eq_norm] at k
    exact (x.le_max s.t z).trans_lt ((max_le hx k).trans_lt
      (pRad_strictAnti p (K.ht_strict hac)))

  let ch : Chart p := ⟨dom, j⟩
  have op : IsOpen dom := isOpen_lt (BLine.continuous_eval s.t) continuous_const
  refine ⟨ch, ⟨⟨op, jm, near, ?_⟩, fun x hx ↦ (radius x hx).trans s.depth, ?_, ?_, tube, ?_⟩⟩
  · intro x hx
    obtain ⟨Q, r⟩ := (h s x hx).poly
    refine ⟨Q, fun z hz ↦ ?_⟩
    have t := r (j z) (jm z hz)
    rwa [je z hz] at t
  · intro x y hx hy e u hu
    apply (h s u hu).close ht _ _ (jm x hx) (jm y hy)
    rwa [je x hx, je y hy]
  · intro g hg z hz
    have m : ch.In z :=
      tube g hg z hz _ (by rw [BLine.pt_apply, dist_self]; exact pRad_nonneg ..)
    have i := cut_mono hc hg
    have r : K.Root s.π g (j z s.t) := by rwa [je z m]
    exact ⟨m, cut_mono h₀ hg,
      fun x hx ↦ ((l s x hx).root g i _ (jm z m) r).symm.trans (near z m x hx),
      fun x hx ↦ (h s x hx).root g i _ (jm z m) r⟩
  · intro g hg z hz b hb hb' w hw e
    rw [min_comm]
    apply d s g (cut_mono hc hg) z hz (j w) (jm w hw) b (hc.trans hb)
      ((K.ht_strict.monotone hb').trans ht)
    rwa [je w hw]

/-- Finite run selected from an infinite shelf. -/
structure Slice (s : Shelf) (H : ℕ) where
  lo : ℤ
  n : ℕ
  small : s.price lo ≤ 1
  end_price : H + (1 : ℝ) ≤ s.price (lo + n)
  gap : ℝ
  gap_pos : 0 < gap
  tiny : gap ≤ s.price lo / 2
  step : ∀ j, j < n → gap ≤ s.delta (lo + j)

namespace Slice

variable {s : Shelf} {H : ℕ} (q : Slice s H)

def idx (j : ℕ) : ℤ := q.lo + j
def price (j) := s.price (q.idx j)
def level (c : ℕ) (j) := max (c : ℝ) (min H (q.price j - 1))

lemma idx_zero : q.idx 0 = q.lo := by simp [idx]
lemma idx_succ (j) : q.idx (j + 1) = q.idx j + 1 := by simp [idx, add_assoc]

lemma price_mono : Monotone q.price := by
  intro i j h
  exact s.strict.monotone (by unfold idx; omega)

lemma price_one : q.price 0 ≤ 1 := by rw [price, q.idx_zero]; exact q.small

lemma gap_le_one : q.gap ≤ 1 := by linarith only [q.tiny, q.small]

lemma gap_half : q.gap ≤ q.price 0 / 2 := by rw [price, q.idx_zero]; exact q.tiny

lemma level_ge (c j : ℕ) : (c : ℝ) ≤ q.level c j := le_max_left _ _

lemma level_le {c} (h : c ≤ H) (j) : q.level c j ≤ H :=
  max_le (by exact_mod_cast h) (min_le_left ..)

lemma level_nn (c j) : 0 ≤ q.level c j := (Nat.cast_nonneg _).trans (q.level_ge ..)

lemma level_mono (c) : Monotone (q.level c) :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right (q.price_mono h) _))

lemma level_zero (c) : q.level c 0 = c :=
  max_eq_left ((min_le_right ..).trans
    ((sub_nonpos.mpr q.price_one).trans (Nat.cast_nonneg _)))

lemma level_top {c} (h : c ≤ H) : q.level c q.n = H :=
  le_antisymm (q.level_le h _) ((le_min le_rfl (le_sub_iff_add_le.mpr q.end_price)).trans
    (le_max_right ..))

lemma level_rat (c j) : Sweep.RatDepth (q.level c j) := by
  have w := (s.rational (q.idx j)).sub .one
  unfold level price
  rw [max_def, min_def]
  split_ifs <;> first | exact w | exact .natCast _

/-- Top can be fixed before choosing bottom price. -/
lemma exists_slice (s : Shelf) (H : ℕ) :
    ∃ A : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ q : Slice s H, q.price q.n ≤ A ∧ q.price 0 ≤ δ := by
  obtain ⟨j, hj⟩ := s.large (H + 1)
  refine ⟨s.price j, fun δ hδ ↦ ?_⟩
  obtain ⟨i, hi⟩ := s.small (min δ 1) (lt_min hδ zero_lt_one)
  obtain ⟨h, id⟩ := le_min_iff.mp hi
  have ij : i ≤ j :=
    s.strict.le_iff_le.mp (id.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hj))
  let n := (j - i).toNat
  have e : i + n = j := by omega
  have ep := congrArg s.price e
  open Topology in
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        0 < r ∧ r ≤ s.price i / 2 ∧ ∀ k : Fin n, r ≤ s.delta (i + k.val) :=
      (eventually_mem_nhdsWithin).and (Eventually.and (mem_nhdsWithin_of_mem_nhds
        (ge_mem_nhds (half_pos (s.pos i))))
          (eventually_all.mpr fun k ↦ mem_nhdsWithin_of_mem_nhds
            (ge_mem_nhds (sub_pos.mpr (s.strict (lt_add_one _))))))
  obtain ⟨r, rp, rl, rs⟩ := this.exists
  let q : Slice s H := ⟨i, n, id, hj.trans ep.ge, r, rp, rl, fun k hk ↦ rs ⟨k, hk⟩⟩
  exact ⟨q, ep.le, by rw [price, q.idx_zero]; exact h⟩

end Slice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store
