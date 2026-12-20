module

public import OAI.NumberTheory.ShaFiniteness.Tape.LossCompare
public import OAI.NumberTheory.ShaFiniteness.Tape.Cuts

/-!
# Degree bounds from local index losses

Appending history only decreases degrees. For nested cuts the decrease of
relative degree is between zero and the history cost times relative length.
In particular, top optimizes for delays beyond the total cost.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Tape
open OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} {S : Square D} (t : Tape S) {X Y : t.Cut}

lemma deg_le_neg_ht (B X) : t.deg B X ≤ - t.ht X := by
  simpa only [List.append_nil, deg_nil] using t.deg_append_le B [] X

lemma deg_nonpos (h : t.Small X) (B) : t.deg B X ≤ 0 :=
  (t.deg_le_neg_ht ..).trans (neg_nonpos.mpr h.ht_nonneg)

variable [t.Valid]

lemma red_bot (v) : t.red v ⊥ = ⊥ :=
  (Tower.Sub.eq_of_rank bot_le (by rw [t.rank_red _ t.adm_bot, len_bot, Tower.Sub.rank_bot])).symm

lemma red_top (v) : t.red v ⊤ = ⊤ :=
  Tower.Sub.eq_of_rank le_top (by
    rw [t.rank_red _ t.adm_top, t.len_top, Tower.Sub.rank_top, t.vert_rank])

@[simp]
lemma loss_bot (B v) : t.loss B v ⊥ = 0 := by
  rw [loss, red_bot, Tower.Sub.idx_bot]

@[simp]
lemma deg_bot (B) : t.deg B ⊥ = 0 := by simp [deg]

variable {m : Move D.K t.Cut}

lemma deg_cons_of_le (hX : t.Adm X) (hm : t.Adm m.X) (h : X ≤ m.X) (B) :
    t.deg (m :: B) X = t.deg B X := by
  rw [deg_cons, Tower.Sub.move, Tower.Sub.idx_part_zero (t.red_mono _ hX hm h)
    (Tower.Lat.down_le _ m.nonneg), mul_zero, sub_zero]

lemma deg_cons_of_ge (hX : t.Adm X) (hm : t.Adm m.X) (h : m.X ≤ X) (B) :
    t.deg (m :: B) X = t.deg B X - m.cost * (len X - len m.X) := by
  rw [t.deg_cons_rank (t.red_mono _ hm hX h), t.rank_red _ hX, t.rank_red _ hm]

lemma deg_cons_top (hm : t.Adm m.X) (B) :
    t.deg (m :: B) ⊤ = t.deg B ⊤ - m.cost * (1 - len m.X) := by
  rw [t.deg_cons_of_ge t.adm_top hm le_top, t.len_top]

lemma le_deg_cons (hX : t.Adm X) (hm : t.Adm m.X) (B) :
    t.deg B X - m.cost * gap X m.X ≤ t.deg (m :: B) X := by
  have h := Tower.Sub.idx_move_le (t.red_mono m.v (hX.inf hm) hm inf_le_right)
    (t.red_mono _ (hX.inf hm) hX inf_le_left) m.nonneg (t.lat B m.v)
  rw [t.rank_red _ hX, t.rank_red _ (hX.inf hm)] at h
  rw [deg_cons, Move.cost, mul_assoc, mul_comm m.d, gap]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h m.v.2.weight_pos.le)

lemma rel_deg_mono {A B} (h : ∀ v, t.lat A v ≤ t.lat B v)
    (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y) :
    t.deg A Y - t.deg A X ≤ t.deg B Y - t.deg B X := by
  linarith [t.deg_diff_mono h (fun v => t.red_mono v hx hy hxy)]

lemma rel_deg_append_le (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y) (A B) :
    t.deg (A ++ B) Y - t.deg (A ++ B) X ≤ t.deg B Y - t.deg B X :=
  t.rel_deg_mono (t.lat_append_le _ _) hx hy hxy

lemma le_rel_deg_cons (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y)
    (m : Move D.K t.Cut) (B) :
    t.deg B Y - t.deg B X - m.cost * (len Y - len X) ≤
      t.deg (m :: B) Y - t.deg (m :: B) X := by
  let L := t.lat B m.v
  let K := (t.red m.v m.X).move m.d L
  let U := t.red m.v X
  let V := t.red m.v Y
  have k := Tower.Sub.idx_mono (show U ≤ V from t.red_mono _ hx hy hxy)
    (show L.down m.d ≤ K from Tower.Sub.down_le_move ..)
  have r : U.rank = len X := t.rank_red _ hx
  have s : V.rank = len Y := t.rank_red _ hy
  have a := U.idx_add L K (L.down m.d)
  have b := V.idx_add L K (L.down m.d)
  rw [U.idx_down, r] at a
  rw [V.idx_down, s] at b
  rw [deg_cons, deg_cons, Move.cost]
  have hw := m.v.2.weight_pos
  linear_combination m.v.2.weight * (b - a + k)

lemma le_rel_deg_append (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y)
    (A : t.Hist) (B) :
    t.deg B Y - t.deg B X - A.cost * (len Y - len X) ≤
      t.deg (A ++ B) Y - t.deg (A ++ B) X := by
  induction A with
  | nil => simp
  | cons m A ih =>
    rw [History.cost_cons, List.cons_append]
    linear_combination ih + t.le_rel_deg_cons hx hy hxy m (A ++ B)

lemma deg_append_lower (hx : t.Adm X) (A : t.Hist) (B) :
    t.deg B X - A.cost * len X ≤ t.deg (A ++ B) X := by
  simpa using t.le_rel_deg_append t.adm_bot hx bot_le A B

lemma deg_lower (hx : t.Adm X) (A : t.Hist) :
    -t.ht X - A.cost * len X ≤ t.deg A X := by
  simpa using t.deg_append_lower hx A []

lemma opt_of_forall_le {B s} (hX : t.Small X)
    (h : ∀ ⦃Y⦄, t.Small Y → t.deg B Y + s * len Y ≤ t.deg B X + s * len X) :
    t.Opt B s X := by
  change (t.delay B).Opt s X
  obtain ⟨Y,hY,eq⟩ := (t.delay_good B).attain s
  exact ⟨hX, ((t.delay_good B).bound hX s).antisymm (eq ▸ h hY)⟩

lemma opt_top (B : t.Hist) : t.Opt B B.cost ⊤ := by
  refine t.opt_of_forall_le t.small_top fun Y hy => ?_
  have k := t.le_rel_deg_append hy.adm t.adm_top le_top B []
  rw [List.append_nil, deg_nil, deg_nil, t.ht_top] at k
  linarith [hy.ht_nonneg]

lemma opt_bot (B : t.Hist) : t.Opt B 0 ⊥ := by
  refine t.opt_of_forall_le t.small_bot fun Y hy => ?_
  simpa using t.deg_nonpos hy B

lemma hn_top {B : t.Hist} {s} (h : B.cost ≤ s) : t.hn B s = ⊤ :=
  top_unique <| (Delay.Good.le_leader (D := t.delay B) (t.opt_top B)).trans
    ((t.delay_good B).mono h)

lemma hn_bot (B : t.Hist) {s} (h : s < 0) : t.hn B s = ⊥ :=
  bot_unique <| (t.delay_good B).opt_mono ((t.delay_good B).opt_leader s) (t.opt_bot B) h

end OAI.NumberTheory.ShaFiniteness.Tape
