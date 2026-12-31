module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scan.Plain
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Scaling scores under translation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


private theorem rank_sub {R S : Arith} (m : AddMap R S)
    (h : ∀ X, S.rank (m.g X) = R.rank X) {X} (p : Sb X) :
    rk (m.g.sub p) = rk p :=
  (S.rank_iso (m.exactG.leftExact.objComp_isIso p).iso.symm).trans (h _)

open scoped Ac

theorem send_defect {R S : Arith} (m : AddMap R S)
    (h : ∀ X, S.rank (m.g X) = R.rank X)
    {X Y Z} (e : IsoA (m.g X) Z) (r : RelA X Y) :
    (e.inv.asRel ≫ᵣ m.g.relMap r).defect (len _) = r.defect (len _) := by
  have l := RelA.defect_seq (len _) e.inv.asRel (m.g.relMap r)
  have k := RelA.le_defect_seq_add' (len _) e.inv.asRel (m.g.relMap r)
  rw [RelA.defect_isIso _ e.inv_isIso, zero_add] at l
  rw [RelA.defect_isIso _ e.inv_isIso, add_zero] at k
  rw [l.antisymm k, defect_eq, defect_eq, h, h, ← m.exactG.sub_rel_dom,
    ← m.exactG.sub_rel_range, ← m.exactG.sub_rel_ker, ← m.exactG.sub_rel_mulVal]
  simp only [rank_sub _ h]

private theorem mul_sup {r : ℝ} (hr : 0 < r) {I : Sort*} (f : I → EReal) :
    ↑r * (⨆ i, f i) = ⨆ i, (↑r : EReal) * f i :=
  GaloisConnection.l_iSup (l := fun x : EReal => ↑r * x) (u := fun x => x / ↑r)
    (fun x y => by simp only; rw [EReal.le_div_iff_mul_le (by exact_mod_cast hr)
      (by simp), mul_comm])

private theorem d_scale {R S : Arith} {m : AddMap R S}
    (hc : m.c.IsEquiv) (hg : m.g.IsEquiv) {r : ℝ} (hr : 0 < r) (ha : m.Affine r 0)
    (B : R.Bundle) (x : B.Cut) :
    (m.bundle B).d (m.g.sub x) = r * B.d x := by
  unfold Bundle.d
  erw [← (hc.sub_surjective (X := B.obj)).iSup_comp, mul_sup hr]
  congr! 1
  ext U
  rw [m.fiber_sub, mul_sup hr]
  have j : IsoA (m.c.sub U).obj (m.c U.obj) :=
    (Sb.incl_monic _).iso (m.exactC.map_monic U.incl_monic) (by simp; rfl)
  simp_rw [hg.faithful.sub_inj, S.deg_iso j, ha U.obj]
  simp

open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}

namespace Console

open Port

variable (c : Console U D)
variable {a : Port D X} {b : Port D Y}

abbrev tx (D : R.wires.SubRightAct (TimeGroup G)) := D.translate false

include c

section
omit [Serre.Available]

theorem tx_eqv (z) : (tx D z).c.IsEquiv ∧ (tx D z).g.IsEquiv := by
  have i := (c.tr.seq_inv z).some
  have e := c.tr.seq_inv z⁻¹
  rw [inv_inv] at e
  exact ⟨.of_inverse (G := (tx D z⁻¹).c) i.c.toAI.symm e.some.c.toAI,
    .of_inverse (G := (tx D z⁻¹).g) i.g.toAI.symm e.some.g.toAI⟩

theorem tx_d (z) (B : (res D).R.Bundle) (p : B.Cut) :
    ((tx D z).bundle B).d ((tx D z).g.sub p) = z.scale * B.d p :=
  d_scale (c.tx_eqv z).1 (c.tx_eqv z).2 z.scale_pos (c.tr.affine z) B p

theorem tx_surj (z) {X} : Function.Surjective ((tx D z).g.sub (X := X)) :=
  (c.tx_eqv z).2.sub_surjective

theorem tx_rk (z) {X} (p : Sb X) : rk ((tx D z).g.sub p) = rk p :=
  rank_sub _ (c.tr.rank z) p

end

variable (a) (z : I → TimeGroup G)

theorem tone_move (i : I) (p : (a.y i).Cut) :
    tone (a.move z) i ((tx D (z i)).g.sub p) = (z i).scale * tone a i p := by
  unfold tone
  erw [c.tx_d, c.tx_rk, EReal.left_distrib_of_nonneg_of_ne_top
    (by exact_mod_cast (z i).scale_pos.le) (by simp), ← EReal.coe_mul,
    ← mul_assoc]
  rfl

theorem listen_move (i : I) (p : (a.y i).Cut) :
    listen (a.move z) i ((tx D (z i)).g.sub p) =
    D.action.act (z i) (listen a i p) := by
  apply (res D).cut_injective
  rw [← c.tr.lifts]
  unfold listen
  rw [c.good.full.cut_ofCut, c.good.full.cut_ofCut]
  exact Relay.pull_send (tx D (z i)) (a.station i) p

abbrev Stable (a : Port D X) := (a.rope c.v).Stable

theorem stable_iff : c.Stable a ↔
    Tendsto (fun i => (a.tag i).defect (len _)) U.f (𝓝 0) :=
  Iff.of_eq (congrArg (fun f => Tendsto f _ _) (funext fun i =>
    send_defect _ (res D).realize.rank_eq ((air D).giso _) (a.tag i)))

variable {a} in
theorem stable_move (h : c.Stable a) : c.Stable (a.move z) :=
  (c.stable_iff _).mpr (((c.stable_iff a).mp h).congr fun i =>
    (send_defect _ (c.tr.rank _) ((tx D (z i)).giso _) (a.tag i)).symm)

variable {a}

theorem readout_top (h : c.Stable a) : c.readout (⊤ : Feed a) = ⊤ := by
  erw [readout, glow_top]
  exact h.cut_top

theorem readout_bot (h : c.Stable a) : c.readout (⊥ : Feed a) = ⊥ := by
  erw [readout, glow_bot]
  exact h.cut_bot

open Rent

private theorem calm_bid [U.CI] (h : c.Stable a) (f : ∀ p : Feed a, c.signal p ≠ ⊤)
    (q : Feed a) (j : I → EReal) {v} (tj : Tendsto j U.f (𝓝 v)) (ne : v ≠ ⊥)
    (k : ∀ p : Feed a, c.readout p = c.readout q → c.signal p < v) :
    ∃ n : ℕ, ∀ᶠ i in U.f, ∀ x,
      a.score i x ≤ j i + ↑(n * breach (c.glow q i) (c.glow q i) x) := by
  suffices ∃ n, ∀ᶠ i in U.f, ∀ x, bid 0 n (q i) (q i) x (tone a i x) ≤ j i by
    obtain ⟨n,hn⟩ := this
    refine ⟨n, ?_⟩
    filter_upwards [hn] with i hi
    intro x
    have w := (c.transfer ..).mp hi x
    rw [bid, cost, zero_mul, zero_add, EReal.coe_neg, ← sub_eq_add_neg,
      EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))] at w
    exact w
  by_contra! bad
  obtain ⟨p,l⟩ := U.saturation_nat
    (P := fun i n x => j i ≤ bid 0 n (q i) (q i) x (tone a i x))
    (fun n => (bad n).mono fun _ ⟨x,e⟩ => ⟨x, fun _ hm =>
      e.le.trans (Rent.mono _ hm.le ..)⟩)
  have b (n) : v ≤ bid 0 n (c.readout q) (c.readout q) (c.readout (a := a) p)
      (c.signal (a := a) p) := by
    refine le_of_tendsto_of_tendsto tj (rope_bid h (c.glow q) _ _ 0 n) ?_
    filter_upwards [l n] with i hi
    erw [c.bid_glow a i (q i) (q i) (p i)]
    exact hi
  obtain ⟨l₁,l₂⟩ := inside ne (f p) b
  apply (k p (l₂.antisymm l₁)).not_ge
  simpa only [bid_inside l₁ l₂, zero_mul, EReal.coe_zero, sub_zero] using b 0

theorem tendsto_score_top (a : Port D X) :
    Tendsto (fun i => a.score i ⊤) U.f (𝓝 (c.signal (⊤ : Feed a))) := by
  refine (c.tendsto_signal _).congr fun i => ?_
  rw [← c.score_tone]
  erw [(air D).g.sub_top]

structure Calm (a : Port D X) : Prop where
  stable : c.Stable a
  finite (p : Feed a) : c.signal p ≠ ⊤
  total : c.signal (⊤ : Feed a) ≠ ⊥
  upper (p : Feed a) : c.readout p = ⊥ → c.signal p ≤ 0
  lower (p : Feed a) : c.readout p = ⊤ → c.signal p ≤ c.signal (⊤ : Feed a)

theorem signal_top (h : a.Valid) : c.signal (⊤ : Feed a) = a.d ⊤ :=
  tendsto_nhds_unique (c.tendsto_score_top a) (c.total h)

theorem calm (h : a.Valid) : c.Calm a where
  stable := (h.calm c.v).stable
  finite p := ne_top_of_le_ne_top (c.d_ne_top h _) (c.signal_le p)
  total := by
    rw [c.signal_top h, ← a.degree_apply (c.ok h)]
    exact a.degree.top_ne_bot
  upper p e := (c.signal_le p).trans_eq (by
    rw [e, ← a.degree_apply (c.ok h)]
    exact a.degree.bot)
  lower p e := (c.signal_le p).trans_eq (by rw [e, c.signal_top h])

theorem valid [U.CI] (h : c.Calm a) : a.Valid where
  graph := h.stable.congr fun i => defect_eq (a.label i)
  upper ε he := by
    obtain ⟨n,s⟩ := c.calm_bid h.stable h.finite ⊥ (fun _ => ε) tendsto_const_nhds
      (by simp) (fun p e => (h.upper p (e.trans (c.readout_bot h.stable))).trans_lt
        (by exact_mod_cast he))
    refine ⟨n, ?_⟩
    filter_upwards [s] with i hi
    erw [glow_bot] at hi
    intro x
    rw [add_comm, EReal.coe_add]
    simpa [breach, gap, Sb.rk_bot] using! hi x
  lower ε he := by
    obtain ⟨u,eu⟩ := show ∃ u : ℝ, ↑u = c.signal (⊤ : Feed a) from
      ⟨_,EReal.coe_toReal (h.finite _) h.total⟩
    have t : Tendsto (fun i => a.score i ⊤ + ε) U.f (𝓝 (↑(u+ε) : EReal)) := by
      rw [EReal.coe_add, eu]
      exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
        (.inr (EReal.coe_ne_top _))).tendsto.comp
        ((c.tendsto_score_top a).prodMk_nhds tendsto_const_nhds)
    obtain ⟨n,s⟩ := c.calm_bid h.stable h.finite ⊤ _ t (by simp) (fun p e =>
      (h.lower p (e.trans (c.readout_top h.stable))).trans_lt
        (by rw [← eu]; exact_mod_cast lt_add_of_pos_right u he))
    refine ⟨n, ?_⟩
    filter_upwards [s] with i hi
    erw [glow_top] at hi
    intro x
    rw [add_comm _ ε, EReal.coe_add, ← add_assoc]
    simpa [breach, gap, Sb.rk_top] using! hi x

variable (a)

def drift (p : Feed a) : Feed (a.move z) := fun i => (tx D (z i)).g.sub (p i)

theorem drift_surj : Function.Surjective (drift a z) := by
  intro q
  choose p hp using fun i => c.tx_surj (z i) (q i)
  exact ⟨p,funext hp⟩

omit c in
theorem drift_top : drift a z ⊤ = ⊤ := funext fun i => (tx D (z i)).g.sub_top

variable {a}

open Scan

theorem drift_moved (p : Feed a) : Moved D z (c.readout p) (c.readout (drift a z p)) := by
  rw [readout_eq, readout_eq]
  exact ⟨_, rfl, congrArg _ (funext fun i =>
    by rw [← c.listen_move]; rfl)⟩

variable {z} {r : ℝ}

theorem signal_drift (h : Pace U z r) (p : Feed a) :
    c.signal (drift a z p) = r * c.signal p := by
  have ne : (↑r : EReal) ≠ 0 := by exact_mod_cast h.pos.ne'
  refine tendsto_nhds_unique (c.tendsto_signal _) ?_
  have m := EReal.continuousAt_mul (p := (r,c.signal p)) (.inl ne) (.inl ne)
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
  exact (m.tendsto.comp ((EReal.tendsto_coe.mpr h.lim).prodMk_nhds (c.tendsto_signal p))).congr
    fun i => (c.tone_move a z i _).symm

theorem readout_drift {K L} (m : Moved D z K L) (p : Feed a) :
    c.readout (drift a z p) = L ↔ c.readout p = K := by
  have t := c.drift_moved z p
  constructor
  · rintro rfl; exact moved_unique (moved_inv t) (moved_inv m)
  · rintro rfl; exact moved_unique t m

variable [U.CI]

theorem move (ha : a.Valid) (h : Pace U z r) : (a.move z).Valid := by
  apply c.valid
  have k := c.calm ha
  have pos : 0 ≤ (↑r : EReal) := by exact_mod_cast h.pos.le
  refine ⟨c.stable_move _ k.stable, fun q => ?_, ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨p,rfl⟩ := c.drift_surj a z q
    rw [c.signal_drift h, EReal.mul_ne_top]
    exact ⟨.inl (by simp),.inl pos,.inl (by simp),.inr (k.finite p)⟩
  · rw [← drift_top, c.signal_drift h, EReal.mul_ne_bot]
    exact ⟨.inl (by simp),.inr k.total,.inl (by simp),.inl pos⟩
  · obtain ⟨p,rfl⟩ := c.drift_surj a z q
    rw [c.signal_drift h, c.readout_drift (moved_fixed D ⟨⊥,(amber U R).sub_bot⟩ z)]
    intro e
    exact (mul_le_mul_of_nonneg_left (k.upper p e) pos).trans_eq (mul_zero _)
  · obtain ⟨p,rfl⟩ := c.drift_surj a z q
    rw [c.readout_drift (moved_top ..), ← drift_top, c.signal_drift h, c.signal_drift h]
    exact fun e => mul_le_mul_of_nonneg_left (k.lower p e) pos

theorem move_d (ha : a.Valid) (h : Pace U z r) {K L} (m : Moved D z K L) :
    (a.move z).d L = r * a.d K := by
  apply le_antisymm
  · obtain ⟨q,w⟩ := c.plain_wins (c.move ha h) (Scan.plain (moved_inv m))
    obtain ⟨p,rfl⟩ := c.drift_surj a z q
    rw [c.wins_iff, c.readout_drift m, c.signal_drift h] at w
    rw [← w.2, ← w.1]
    exact mul_le_mul_of_nonneg_left (c.signal_le p) (by exact_mod_cast h.pos.le)
  · obtain ⟨p,w⟩ := c.plain_wins ha (Scan.plain m)
    rw [c.wins_iff] at w
    rw [← w.2, ← c.signal_drift h, ← (c.readout_drift m p).mpr w.1]
    exact c.signal_le _

theorem wins_drift (ha : a.Valid) (h : Pace U z r) {K L} (m : Moved D z K L)
    (p : Feed a) (w : c.Wins p K) : c.Wins (drift a z p) L := by
  rw [c.wins_iff] at w
  rw [c.wins_iff, c.readout_drift m, c.signal_drift h, c.move_d ha h m, w.1, w.2]
  exact ⟨rfl,rfl⟩

theorem move_plus (ha : a.Valid) (hb : b.Valid) (e : a.c = b.c) (h : Pace U z r) :
    ((a.plus b).move z).Alike ((a.move z).plus (b.move z)) :=
  c.station_alike (c.move (c.plus ha hb e) h) rfl fun i =>
    ⟨_,Relay.send_plus (tx D (z i)) (a.station i) (b.station i)⟩

theorem move_tensor (ha : a.Valid) (hb : b.Valid) (h : Pace U z r) :
    ((a.tensor b).move z).Alike ((a.move z).tensor (b.move z)) :=
  c.station_alike (c.move (c.tensor ha hb) h)
    (funext fun i => mul_add (z i).scale (a.c i) (b.c i)) fun i =>
      ⟨_,(Relay.send_tensor (tx D (z i)) (a.station i) (b.station i)).symm⟩

theorem move_idle (X : Clear U R) (h : Pace U z r) :
    ((Port.idle D X).move z).Alike (Port.idle D X) :=
  c.station_alike (c.move (c.idle X) h) (funext fun i => mul_zero (z i).scale) fun i =>
    ⟨_,Relay.send_idle (tx D (z i)) _⟩

theorem one_move (ha : a.Valid) : (a.move 1).Alike a := by
  have pace : Pace U (1 : I → TimeGroup G) 1 :=
    ⟨zero_lt_one, tendsto_const_nhds.congr fun _ => TimeGroup.scale_one.symm⟩
  refine c.station_alike (c.move ha pace) (by ext; simp [Port.move]) fun i => ?_
  have j := (Relay.send_iso (tx D 1) c.tr.one.some (a.station i)).agrees
  rw [Relay.send_id] at j
  exact j

theorem mul_move {z' : I → TimeGroup G} {r'} (ha : a.Valid)
    (h : Pace U z r) (h' : Pace U z' r') :
    ((a.move z).move z').Alike (a.move (z * z')) := by
  refine c.station_alike (c.move (c.move ha h) h') ?_ fun i => ?_
  · ext; simp [Port.move,TimeGroup.scale_mul]; ring
  · have j := (Relay.send_iso _ (c.tr.seq (z i) (z' i)).some (a.station i)).agrees
    rw [Relay.send_seq] at j
    exact j

end Console

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
