module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SocketAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Socket.Meter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Lace
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseRead
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Socket screens

Assembly, part one: the screen of allowed reads at a slot.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections _root_.MeasureTheory OrderDual
open scoped NNReal

namespace Socket

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {V : Socket k b}

/-- Background assumptions for assembling the surface. -/
structure Context (V : Socket k b) : Prop where
  hk : k.Laws
  hb : b.Valid
  ok : V.OK

/-- The cuts we use are literally the allowed readings. -/
structure Cut (h : Context V) (X : Shape K) (A : Alphabet) where
  ink : k.Ink (b.r.tile A)
  mem : V.allows X.thick A ink

namespace Cut

open CategoryTheory.Langlands

variable {h : Context V} {X Y : Shape K} {A B C : Alphabet} {w : ℝ}

theorem ink_injective : Function.Injective (ink : Cut h X A → _) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ e
  cases e
  rfl

instance : Lattice (Cut h X A) :=
  letI : Min (Cut h X A) := ⟨fun x y ↦ ⟨_, h.ok.inf x.mem y.mem⟩⟩
  letI : Max (Cut h X A) := ⟨fun x y ↦ ⟨_, h.ok.sup x.mem y.mem⟩⟩
  letI : LE (Cut h X A) := ⟨fun x y ↦ x.ink ≤ y.ink⟩
  letI : LT (Cut h X A) := ⟨fun x y ↦ x.ink < y.ink⟩
  ink_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem normal (x : Cut h X A) : k.Normal (b.r.tile A) X.thick x.ink :=
  h.ok.normal x.mem

theorem read (x : Cut h X A) : k.Read (b.r.tile A) X.thick x.ink := x.normal.read

theorem ink_le (hw : X.thick.mass < w) {x y : Cut h X A} :
    x.ink w ≤ y.ink w ↔ x ≤ y :=
  h.hk.normal_le x.normal y.normal hw

theorem ink_ext (hw : X.thick.mass < w) {x y : Cut h X A}
    (e : x.ink w = y.ink w) : x = y :=
  ink_injective ((h.hk.normal_eq x.normal y.normal hw).mp e)

theorem ink_inf (x y : Cut h X A) : (x ⊓ y).ink w = x.ink w ⊓ y.ink w := rfl

theorem ink_sup (x y : Cut h X A) : (x ⊔ y).ink w = x.ink w ⊔ y.ink w := rfl

section
variable (h)

def st (X : Shape K) (d : S.Cut A) : Cut h X A :=
  ⟨_, h.ok.draw _ d⟩

theorem ink_st (hw : X.thick.mass < w) (d : S.Cut A) :
    (st h X d).ink w = k.slot (b.r.tile A) w X.thick ⊓ k.st (b.r.tile A) w (toDual (b.trait d)) :=
  h.hk.resize_eq _ (h.hk.draw ..) (max_lt hw hw)

theorem ink_st_bot : (st h X (⊥ : S.Cut A)).ink = ⊥ := by
  funext w
  change _ = (⊥ : k.Ecut _ w)
  rcases lt_or_ge X.thick.mass w with hw | hw
  · rw [ink_st h hw, h.hb.bot, Seat.st, ofDual_toDual, AF.sub_top, toDual_top, inf_bot_eq]
  · exact (st h X _).normal.bot hw

theorem ink_st_top (hw : X.thick.mass < w) :
    (st h X (⊤ : S.Cut A)).ink w = k.slot (b.r.tile A) w X.thick := by
  rw [ink_st h hw, h.hb.top, Seat.st, ofDual_toDual, AF.sub_bot, toDual_bot, inf_top_eq]
end

instance : BoundedOrder (Cut h X A) where
  bot := st h X ⊥
  bot_le x := show (st h X ⊥).ink ≤ x.ink from (ink_st_bot h).trans_le bot_le
  top := st h X ⊤
  le_top x := by
    obtain ⟨w, hw⟩ := exists_gt X.thick.mass
    exact (ink_le hw).mp ((x.read.le_slot hw).trans_eq (ink_st_top h hw).symm)

theorem ink_top (hw : X.thick.mass < w) :
    (⊤ : Cut h X A).ink w = k.slot (b.r.tile A) w X.thick := ink_st_top h hw

theorem ink_bot : (⊥ : Cut h X A).ink = ⊥ := ink_st_bot h

/-! ### Occupancy and rank -/

def occ (x : Cut h X A) : Profile K.G :=
  k.occ (b.r.tile A) X.thick x.ink

theorem rk_ink (hw : X.thick.mass < w) (x : Cut h X A) :
    rk (x.ink w) = x.occ.mass :=
  h.hk.rk_read x.read hw

theorem occ_mono {x y : Cut h X A} (e : x ≤ y) : x.occ ≤ᵐ[K.κ] y.occ := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  exact h.hk.occ_mono x.read y.read hw ((ink_le hw).mpr e)

theorem occ_mod (x y : Cut h X A) :
    ∀ᵐ z ∂K.κ, (x ⊓ y).occ z + (x ⊔ y).occ z = x.occ z + y.occ z :=
  (h.hk.occ_mod x.read y.read).mono fun _ hz ↦ (add_comm ..).trans hz

theorem occ_ext {x y : Cut h X A} (hle : x ≤ y) (e : x.occ =ᵐ[K.κ] y.occ) : x = y := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext hw
  apply eq_of_le_of_rk_ge ((ink_le hw).mpr hle)
  rw [rk_ink hw, rk_ink hw]
  exact (Side.low.mass_congr e).ge

theorem occ_st (h : Context V) (X : Shape K) (d : S.Cut A) :
    ∀ᵐ z ∂K.κ, (st h X d).occ z = rk d * X.thick z := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  have e := h.hk.occ_draw _ X.thick (toDual (b.trait d))
  rw [Seat.rk_trait_dual h.hb d] at e
  filter_upwards [h.hk.occ_congr (st h X d).read (h.hk.draw ..) hw (ink_st h hw d), e]
    with z hz he
  exact hz.trans he

theorem occ_top : (⊤ : Cut h X A).occ =ᵐ[K.κ] X.thick := by
  simpa using! occ_st h X (⊤ : S.Cut A)

theorem occ_le (x : Cut h X A) : x.occ ≤ᵐ[K.κ] X.thick :=
  (occ_mono (le_top (a := x))).trans occ_top.le

theorem occ_bot : (⊥ : Cut h X A).occ =ᵐ[K.κ] (0 : Profile K.G) := by
  simpa using! occ_st h X (⊥ : S.Cut A)

def meter (h : Context V) (X : Shape K) (A : Alphabet) : Meter X (Cut h X A) :=
  ⟨occ, occ_mono, occ_le, fun x y ↦ occ_mod x y, occ_ext⟩

instance : Ranked (Cut h X A) := (meter h X A).ranked

theorem rk_eq (x : Cut h X A) : rk x = X.side.mass x.occ / X.mass := rfl

theorem mass_mul_rk (x : Cut h X A) : X.mass * rk x = X.side.mass x.occ :=
  (meter h X A).mass_mul_rate x

def rank (X : Shape K) := X.mass / X.mass

theorem rank_spec (X : Shape K) : rank X = 0 ∨ rank X = 1 := by
  rcases X.mass_nonneg.eq_or_lt with e | e
  · exact .inl (by rw [rank, ← e, zero_div])
  · exact .inr (div_self e.ne')

theorem rank_one (X : Shape K) : rank X = 1 ↔ 0 < X.mass := by
  rcases X.mass_nonneg.eq_or_lt with e | e
  · simp [rank, ← e]
  · exact iff_of_true (div_self e.ne') e

theorem rk_top : rk (⊤ : Cut h X A) = rank X := by
  rw [rk_eq, X.side.mass_congr occ_top]
  rfl

theorem mass_occ_st (h : Context V) (X : Shape K) (s : Side) (d : S.Cut A) :
    s.mass (st h X d).occ = rk d * s.mass X.thick := by
  let c : ℝ≥0 := ⟨rk d, rk_nonneg d⟩
  have e : (st h X d).occ =ᵐ[K.κ] (c • X.thick : Profile K.G) := occ_st h X d
  rw [s.mass_congr e, s.mass_smul]
  rfl

theorem rk_st (h : Context V) (X : Shape K) (d : S.Cut A) :
    rk (st h X d) = rank X * rk d := by
  rw [rk_eq, mass_occ_st, mul_div_assoc, mul_comm]
  rfl

/-! ### Completeness -/

instance : MetricSpace (Cut h X A) := Ranked.metricSpace _

instance : RankMetric (Cut h X A) := ⟨fun _ _ ↦ rfl⟩

theorem bound_ink (hw : X.thick.mass < w) :
    ∃ C, 0 ≤ C ∧ RankBound (fun x : Cut h X A ↦ x.ink w) C := by
  obtain ⟨C, hC, hc⟩ := (meter h X A).upper .low
  refine ⟨C, hC, fun x y he ↦ ?_⟩
  rw [rk_ink hw, rk_ink hw]
  exact hc _ _ he

theorem lower_ink (hw : X.thick.mass < w) :
    ∃ C, 0 ≤ C ∧ ∀ x y : Cut h X A, x ≤ y →
      rk y - rk x ≤ C * (rk (y.ink w) - rk (x.ink w)) := by
  obtain ⟨C, hC, hc⟩ := (meter h X A).lower .low
  refine ⟨C, hC, fun x y he ↦ ?_⟩
  rw [rk_ink hw, rk_ink hw]
  exact hc _ _ he

theorem embedding_ink (hw : X.thick.mass < w) :
    IsUniformEmbedding (fun x : Cut h X A ↦ x.ink w) := by
  obtain ⟨C, hC, hc⟩ := lower_ink (h := h) (A := A) hw
  apply AntilipschitzWith.isUniformEmbedding (K := ⟨C, hC⟩)
  · refine AntilipschitzWith.of_le_mul_dist (fun x y ↦ ?_)
    rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq, ← ink_sup, ← ink_inf]
    exact hc _ _ (inf_le_left.trans le_sup_left)
  · obtain ⟨D, hD, hd⟩ := bound_ink (h := h) (A := A) hw
    apply LipschitzWith.uniformContinuous (K := ⟨D, hD⟩)
    refine LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)
    rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq, ← ink_sup, ← ink_inf]
    exact hd (inf_le_left.trans le_sup_left)

section
variable [LengthComplete R.G]
open Filter
open scoped Topology RankMetric

private theorem complete : CompleteSpace (Cut h X A) := by
  obtain ⟨w, hw⟩ := exists_gt X.thick.mass
  have hem := embedding_ink (h := h) (A := A) hw
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have : CauchySeq (fun n ↦ (u n).ink w) := hu.map hem.uniformContinuous
  obtain ⟨x, hx, -, ht⟩ := h.hk.normal_closed (u := fun n ↦ (u n).ink)
    (Eventually.of_forall fun n ↦ (u n).normal) hw this.tendsto_limUnder
  exact ⟨⟨x, h.ok.closed hx _ (fun n ↦ (u n).mem) ht⟩,
    hem.isEmbedding.tendsto_nhds_iff.mpr (ht w)⟩

instance : RankCC (Cut h X A) where
  complete _ _ :=
    letI : CompleteSpace (Cut h X A) := complete
    isClosed_Icc.isComplete

instance : CompleteLattice (Cut h X A) := Ranked.completeLattice _

instance : CutOK (Cut h X A) where
  rk_bot := by rw [rk_eq, X.side.mass_congr occ_bot, X.side.mass_zero, zero_div]
end

/-! ### Static cuts and ports -/

def push (p : Port A B) (x : Cut h X A) : Cut h X B :=
  ⟨_, h.ok.lace p x.mem⟩

theorem ink_push (p : Port A B) (x : Cut h X A) :
    (push p x).ink w = k.laceAt b p w (x.ink w) := rfl

theorem st_inf (h : Context V) (X : Shape K) (d e : S.Cut A) :
    st h X (d ⊓ e) = st h X d ⊓ st h X e := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext hw
  rw [ink_inf, ink_st h hw, ink_st h hw, ink_st h hw, h.hb.inf]
  simp only [Seat.st, ofDual_toDual]
  rw [(tLeft_exact _).sub_sup, toDual_sup]
  rw [inf_inf_inf_comm _ _ (k.slot _ _ _), inf_idem]

theorem st_sup (h : Context V) (X : Shape K) (d e : S.Cut A) :
    st h X (d ⊔ e) = st h X d ⊔ st h X e := by
  have m : Monotone (st h X (A := A)) := by
    intro u v he
    rw [← inf_eq_left, ← st_inf, inf_eq_left.mpr he]
  symm
  apply eq_of_le_of_rk_ge (sup_le (m le_sup_left) (m le_sup_right))
  apply le_of_eq
  rw [← add_left_inj (rk (st h X d ⊓ st h X e)), rk_sup_add_rk_inf, ← st_inf,
    rk_st, rk_st, rk_st, rk_st, ← mul_add, rk_sup_add_rk_inf, mul_add]

theorem st_push (h : Context V) (X : Shape K) (p : Port A B) (d : S.Cut A) :
    st h X (S.push p d) = push p (st h X d) := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext hw
  rw [ink_push, ink_st h hw, ink_st h hw, h.hb.push,
    k.laceAt_inf, k.laceAt_slot, k.laceAt_st, ofDual_toDual]

theorem occ_push (p : Port A B) (x : Cut h X A) : (push p x).occ =ᵐ[K.κ] x.occ := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply Seat.ae_eq_of_masks
  intro s hs
  rw [occ, occ, ← h.hk.rk_mask (push p x).read hw, ← h.hk.rk_mask x.read hw]
  rw [ink_push, ← k.laceAt_slot b p, ← k.laceAt_inf, k.rk_laceAt]

private theorem occ_indep_smul {p : Port A C} {q : Port B C} (hpq : p.Apart q)
    (x : Cut h X A) (d : S.Cut B) :
    let c : ℝ≥0 := ⟨rk d, rk_nonneg d⟩
    (push p x ⊓ push q (st h X d)).occ =ᵐ[K.κ] (c • x.occ : Profile K.G) := by
  intro c
  obtain ⟨w, hw⟩ := exists_gt X.thick.mass
  apply Seat.ae_eq_of_masks
  intro s hs
  have sm (f : Profile K.G) : (c • f).mass = rk d * f.mass := Side.low.mass_smul _ _
  rw [Seat.restrict_smul, sm, occ, occ, ← h.hk.rk_mask x.read hw,
    ← h.hk.rk_mask (read _) hw, ink_inf, ink_push q, ink_st h hw,
    k.laceAt_inf, k.laceAt_slot, ← inf_assoc,
    inf_eq_left.mpr ((push p x).read.le_slot hw), ink_push, inf_right_comm,
    ← k.laceAt_slot b p, ← k.laceAt_inf, k.laceAt_indep _ hpq,
    Seat.rk_trait_dual h.hb, mul_comm]

theorem occ_indep {p : Port A C} {q : Port B C} (hpq : p.Apart q)
    (x : Cut h X A) (d : S.Cut B) :
    ∀ᵐ z ∂K.κ, (push p x ⊓ push q (st h X d)).occ z = x.occ z * rk d :=
  (occ_indep_smul hpq x d).mono fun _ he ↦ he.trans (mul_comm ..)

theorem push_top (p : Port A B) : push p (⊤ : Cut h X A) = ⊤ := by
  exact (st_push h X p ⊤).symm.trans (by rw [S.push_top]; rfl)

theorem push_bot (p : Port A B) : push p (⊥ : Cut h X A) = ⊥ := by
  exact (st_push h X p ⊥).symm.trans (by rw [S.push_bot]; rfl)

theorem indep {p : Port A C} {q : Port B C} (hpq : p.Apart q)
    (x : Cut h X A) (d : S.Cut B) :
    rk (push p x ⊓ push q (st h X d)) = rk x * rk d := by
  erw [rk_eq, rk_eq, X.side.mass_congr (occ_indep_smul hpq x d),
    X.side.mass_smul, mul_div_assoc, mul_comm]
  rfl

@[instance_reducible] def screen [LengthComplete R.G] (h : Context V)
    (X : Shape K) : Screen S where
  rank := rank X
  rank_spec := rank_spec X
  Cut := Cut h X
  rk_top _ := rk_top
  push := push
  push_refl x := ink_injective (k.lace_refl b x.ink)
  push_trans p q x := ink_injective (k.lace_trans b p q x.ink)
  rk_push p x := by rw [rk_eq, rk_eq, X.side.mass_congr (occ_push p x)]
  push_top := push_top
  push_bot := push_bot
  push_inf p x y := ink_injective (funext fun w ↦ k.laceAt_inf b p w (x.ink w) (y.ink w))
  push_sup p x y := ink_injective (funext fun w ↦ k.laceAt_sup b p w (x.ink w) (y.ink w))
  st := st h X
  rk_st := rk_st h X
  st_top := rfl
  st_bot := rfl
  st_inf := st_inf h X
  st_sup := st_sup h X
  st_push := st_push h X
  indep := indep

end Cut
end Socket
end OAI.NumberTheory.Langlands.GaloisReciprocity
