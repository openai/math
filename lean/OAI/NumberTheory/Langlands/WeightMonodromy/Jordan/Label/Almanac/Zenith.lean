module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Numeric
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Breeze
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Launch
public import OAI.NumberTheory.Langlands.FinPlace.Selection
import OAI.NumberTheory.Langlands.FinPlace.SparseContact
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic

/-!
# Jordan two-scale schedule: meshes on the common upper field

Either scale generates mesh entries (critical or late). Here we lift them
bead-for-bead to the common field and check quantitative margins.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real

open GField Incidence

variable {K : GField}

/-- Upper label field and marked place over the base place. -/
structure Zenith (b : Base) (v : FinPlace K) : Prop where
  le : b.K ≤ K
  below : v.below le = b.v
  tame : ¬ v.p.val ∣ v.relE le

structure Entry (b : Base) (t : ℕ) where
  S : Finset b.K.G
  pick : b.v.Pickets S
  j : ℕ
  lower : critical D t ≤ j
  upper : j ≤ t ^ 2
  n : ℕ
  many : cuts b ≤ n
  few : (n : ℝ) ≤ R t ^ 6

variable {b : Base} {t : ℕ} {H M : ℝ} {v : FinPlace K}

lemma cuts_pos (b : Base) : 0 < cuts b :=
  Nat.ceil_pos.mpr (mul_pos (by norm_num) (span_pos _))

namespace Entry

lemma pos (e : Entry b t) : 0 < e.n := (cuts_pos b).trans_le e.many

lemma fine (e : Entry b t) : span b / e.n ≤ 1/16 := by
  have many : 16 * span b ≤ e.n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr e.many)
  rw [div_le_iff₀ (by exact_mod_cast e.pos)]
  linarith

end Entry

namespace Zenith

variable (z : Zenith b v) (e : Entry b t)

def mesh : Meshed K.G (Fin e.n) :=
  Sparse.launch (lifts z.le e.S) (span b) (e.j * L b) e.n

include z

lemma prime : v.p = b.p := by rw [Base.p, ← z.below, FinPlace.p_below]

lemma log : logPrime v.p = L b := by rw [z.prime]; rfl

lemma phase_L : v.phaseData.L = L b := z.log

lemma pick_below : (v.below z.le).Pickets e.S := z.below.symm ▸ e.pick

lemma sheet : (z.mesh e).Sheet v.phaseData (b.v.inertiaDeg ℚ) (v.relE z.le) := by
  have reg := v.regular_lifts z.le (z.pick_below e)
  rw [z.below] at reg
  have pos : 0 < v.phaseData.L := by rw [z.phase_L]; exact L_pos _
  exact Sparse.sheet_launch _ _ _ _ reg pos (by rw [z.phase_L]; rfl)
    (e.fine.trans (by norm_num)) e.pos

def chart (z : Zenith b v) (e : Entry b t) : Chart v.phaseData where
  Cell := Fin e.n
  Q := z.mesh e
  f := b.v.inertiaDeg ℚ
  k := v.relE z.le
  sheet := z.sheet e

lemma mem {g} : g ∈ (z.mesh e).S ↔ res z.le g ∈ e.S := mem_lifts

lemma len : (z.mesh e).I.span = span b := Sparse.span_launch ..

lemma contact : v.phaseData.ContactLE (z.mesh e).S (L b) := by
  rw [← z.log]
  exact v.contactLE_lifts_tame z.le z.tame (z.pick_below e)

lemma density : (z.mesh e).density = e.S.card / (b.K.d : ℝ) := by
  rw [Side.density, K.card_G, div_eq_div_iff
    (Nat.cast_ne_zero.mpr K.d_pos.ne') (Nat.cast_ne_zero.mpr b.K.d_pos.ne')]
  exact_mod_cast show (z.mesh e).S.card * b.K.d = e.S.card * K.d from card_lifts ..

lemma ord_one : (z.mesh e).highOrd 1 ≤ 2 * (b.K.d : ℝ) := by
  rw [Side.highOrd, div_le_iff₀ (z.sheet e).good.horiz_pos, Side.horiz, z.len, z.density,
    mul_assoc (2 : ℝ), mul_left_comm (b.K.d : ℝ) (span b),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr b.K.d_pos.ne'), ← mul_assoc]
  refine one_le_mul_of_one_le_of_one_le (by linarith only [span_bound b]) ?_
  exact_mod_cast Finset.card_pos.mpr e.pick.nonempty

variable (p : Scale b t H M)

include p

lemma ord_le : (z.mesh e).highOrd H ≤ R t * H := by
  rw [Side.highOrd, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ p.pos.le
  rw [← one_div]
  exact (z.ord_one e).trans p.degree

lemma coeff_top : (z.chart e).coeff ≤ R t := by
  have k : v.relE z.le ≤ v.phaseData.e :=
    Nat.le_of_dvd v.phaseData_valid.e_pos ⟨_, (v.relE_mul z.le).symm⟩
  have epos : 0 < (v.phaseData.e : ℝ) := by exact_mod_cast v.phaseData_valid.e_pos
  change (z.mesh e).highOrd 1 * v.relE z.le * (v.phaseData.L / v.phaseData.e) ≤ _
  rw [mul_assoc, z.phase_L]
  apply le_trans _ p.coeff
  have last : v.relE z.le * (L b / v.phaseData.e) ≤ L b :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k)
      (div_nonneg (L_pos b).le epos.le)).trans (mul_div_cancel₀ _ epos.ne').le
  exact mul_le_mul (z.ord_one e) last (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (L_pos _).le epos.le)) (by positivity)

lemma fits : Sparse.Fits (T t) H M (z.mesh e) where
  lo := p.floor_le e.upper
  hi := neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (L_pos _).le)
  ord_min := by
    have g := (z.sheet e).good
    rw [Side.highOrd, one_le_div g.horiz_pos]
    apply g.horiz_le.trans
    rw [z.len]
    exact p.span_le.trans (p.r_le.trans p.T_le)
  ord_max := (z.ord_le e p).trans p.ord_top
  deep := by
    have : (z.mesh e).I.hi = -(e.j * L b) := rfl
    rw [this, neg_neg]
    exact p.deep ((z.sheet e).good.highOrd_pos p.pos).le (z.ord_le e p) e.lower
  fine := Sparse.fine_launch _ _ _ _ e.fine
  count := by
    rw [Nat.card_fin]
    exact e.few.trans ((r_pow_le p.r_one (by decide)).trans (le_trans p.size.M_min p.size.M_max))

lemma ready : (z.chart e).Ready p.dial H p.dial.thick :=
  ⟨L b, z.contact e, p.ready (z.ord_le e p) e.lower⟩

lemma late (hj : 2 * critical D t ≤ e.j) : (z.chart e).Ready p.dial H p.dial.step :=
  ⟨L b, z.contact e, p.late (z.ord_le e p) hj⟩

lemma sharp (hj : e.j = critical D t) (hn : (e.n : ℝ) = R t ^ 6)
    (hc : 1 ≤ (z.chart e).coeff) : (z.chart e).Sharp p.dial H where
  narrow i := by
    have part := (z.sheet e).good.partition
    refine p.narrow hc (z.coeff_top e p) ?_ ?_ (le_of_lt (part.pos i)) ?_
    · rw [← hj]
      exact (part.le i).1
    · rw [← hj]
      exact (part.le i).2
    · rw [← hn]
      exact le_of_eq (Sparse.span_cell_launch _ _ _ _ i)
  tame g hg k hk eq ne :=
    v.contact_lifts_tame z.le z.tame (z.pick_below e) hg hk ne eq

omit p

lemma full_support (full : b.Full e.S) :
    v.phaseData.support (z.mesh e).S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  apply (v.mem_support_lifts z.le e.S r).mpr
  suffices ∀ k, k ∈ b.v.phaseData.support e.S by
    rw [← z.below] at this
    exact this _
  intro k
  obtain ⟨g, rfl⟩ := b.v.row_surjective k
  obtain ⟨g', hg, hd⟩ := full g
  exact FinPlace.row_mem_support.mpr
    ⟨g', hg, by simpa using (b.v.decomp ℚ).inv_mem hd⟩

lemma aux (hv : b.Valid) (hc : e.S.card = 1) :
    ∃ e' : Entry b t,
      Disjoint (v.phaseData.support (z.mesh e).S)
        (v.phaseData.support (z.mesh e').S) := by
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
  obtain ⟨x, hx⟩ := FinPlace.exists_disjoint_singleton hv g
  let e' : Entry b t := { e with S := {x}, pick := b.v.pickets_singleton x }
  refine ⟨e', v.disjoint_support_lifts z.le ?_⟩
  rw [z.below, hg]
  exact hx

lemma coeff_eq {t' : ℕ} (e' : Entry b t') (hs : e.S.card = e'.S.card) :
    (z.chart e).coeff = (z.chart e').coeff := by
  have : (z.mesh e).horiz = (z.mesh e').horiz := by
    rw [Side.horiz, Side.horiz, z.len, z.len, z.density, z.density, hs]
  unfold Chart.coeff chart
  dsimp only [Side.highOrd]
  rw [this]

end Zenith

lemma Scale.entry_exists (p : Scale b t H M) : Nonempty (Entry b t) :=
  ⟨⟨{1}, b.v.pickets_singleton _, critical D t, le_rfl, p.critical_le,
    cuts b, le_rfl, p.cuts_le.trans (le_self_pow₀ p.r_one (by decide))⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
