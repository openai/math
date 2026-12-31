module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Flashpoint

/-!
# Receipts and activation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign Trial Sampling _root_.Topology
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {s : w.Face} {a : Trial w}

open Ramp MulOpposite

namespace Trial

variable (a : Trial w) {i : a.I}

lemma inside_put (s : w.Face) {n} {x : a.Pose i} (hx : a.Open n x) (y) :
    Inside a (a.put s x y) := by
  intro b j hj
  have e : (a.put s x y b).offset = (x b).offset :=
    ((a.watch s b).sees i).offset_repose (w.views s b) (x b) _
  rw [e]; exact (hx b).inside j hj

/-- Undo marking, then install new labels. -/
lemma echo (s : w.Face) {x : a.Pose i} (ins : Inside a x)
    (g : (l.roster w.Slot).JAll) (d : w.setting.D)
    (blur : ∀ j, l.geometry.Blur ((op g • a.label x) j) (d j)) :
    ∃ z, a.Echo x z ∧ Inside a z ∧ a.label z = d ∧
      a.strings s z = (a.scene s i).shift g⁻¹ (a.strings s x) := by
  let mark b (j : w.Slots b) := (g ⟨b, j⟩)⁻¹
  let y b := (x b).remark (mark b)
  let z : a.Pose i := fun b =>
    ⟨fun j => {(y b).pair j with label := d ⟨b, j⟩}, (y b).offset⟩
  refine ⟨z, fun b => ⟨mark b, rfl, fun _ => rfl, ?_⟩, fun b => ins b, rfl, rfl⟩
  let := l.action
  intro j
  change l.geometry.Blur (op (g ⟨b,j⟩)⁻¹⁻¹ • _) _
  rw [inv_inv]
  exact blur _

end Trial

lemma Ramp.receipt (M : Ramp a) (c : w.Claim s) (hon : w.landing.Honest c.toPacket)
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ i in a.U.f, ∀ g : (l.roster w.Slot).JAll, ∀ x : a.Pose i,
      Inside a x → op g • a.label x ∈ c.sel →
      CrossNear (.const (R + M.d)) (g • c.x) (a.strings s x) →
      ∃ z, a.Echo x z ∧ ⟨i, z⟩ ∈ M.zone c R := by
  filter_upwards [M.to_zone c R hR] with i hi g x ins sel near
  obtain ⟨d, hd, blur⟩ := hon.locates _ sel
  obtain ⟨z, e, inz, lab, st⟩ := a.echo s ins g d blur
  refine ⟨z, e, hi z inz ?_ (lab.symm ▸ hd)⟩
  rw [st]
  have eq : (w.sheet s).shift g⁻¹ (g • c.x) = c.x := inv_smul_smul g c.x
  exact eq ▸ near.shifted g⁻¹

lemma Squall.Alarm.blocks {M : Ramp a} {R b low D : ℝ} {c : w.Claim s}
    {g : (l.roster w.Slot).JAll}
    {q : Squall a s} {h k}
    (v : q.Alarm h k) (tune : w.Tuned) (soft : (w.sheet s).Soft)
    (hon : w.landing.Honest c.toPacket)
    (e : q.Stock)
    (pay : q.High (M.zone c R) b)
    (hR : 0 < R) (hD : 0 < D) (hd : R + M.d ≤ D)
    {γ} (walk : Passage q.V.ultra q.label c g γ)
    {y} (near : y ∈ (w.sheet s).ball (g • c.x) D) (lt : low < b) :
    ∀ᶠ j in q.V.f, ∀ z, CrossNear (.const D) y z → low ≤ e.flux.charge (w.lens s) j z := by
  obtain ⟨u, lu, ub⟩ := exists_between lt
  obtain ⟨n, hn⟩ := v.allows
  filter_upwards [q.tends.eventually (M.receipt c hon R hR),
    q.tends.eventually (a.complete tune), q.chime,
    walk.sel, walk.tends.eventually (soft D c.x g),
    pay u ub, e.crossing y hD (sub_pos.mpr lu)]
    with j receipt hc chime sel close pay price z hz
  have gy : CrossNear (.const D) (g • c.x) y := Near.crossNear near
  obtain ⟨p, echo, zone⟩ := receipt (γ j) (a.put s (q.x j) z)
    (a.inside_put s (hn j) z) (by rw [a.label_put]; exact sel)
    (by
      rw [a.strings_put s hc]
      exact (close.crossNear.symm.trans (gy.trans hz)).mono (Shape.Depths.const_mono hd))
  linarith [pay p zone, chime _ p echo, abs_le.mp (price z hz)]

lemma Weather.hot [MatchAPI] [RippleAPI.{0}] (api : BallChordAPI)
    {A : Type*} [Preorder A] {P : Surface a.Sky A}
    (wthr : Weather P) (tune : w.Tuned) (soft : ∀ s, (w.sheet s).Soft) :
    Hot P where
  expand fit _ yes := wthr.expand tune fit yes
  tuned := by
    intro s M T h g t ε μ m ξ c d j N clear R dR z yes pay
    obtain ⟨K, hk⟩ := m.left.capped
    refine a.strikes_home (a.face s) s
      (wthr.strikes m.right.capped (K - μ + t*j*R) yes ?_)
    intro q carry v
    obtain ⟨α, e, follow, st⟩ := v.spark tune m.steady m.proper m.comparator m.err.le
    have Rp := (clear.c_pos.trans clear.lt).trans_le dR
    obtain ⟨i, k, γ, walk, y, sel, fee, x, _, near, low, lt, drought⟩ :=
      clear.dispatch.flare api m.ball follow st m.steady m.proper m.comparator m.left.trap
        (m.shot ξ clear.ξ_le)
        clear.c_pos clear.low clear.lt m.pos m.room.le Rp.le
    have rain := carry (M.zone (N i) R) _ (by gcongr; apply hk) (pay i y sel fee)
    have le : R + M.d ≤ d + R := by
      rw [add_comm]
      exact add_le_add (m.gap.trans (clear.low.trans clear.lt.le)) le_rfl
    have rain' := v.blocks tune (soft s) (clear.honest i) e rain Rp
      (add_pos (clear.c_pos.trans clear.lt) Rp) le walk near lt
    obtain ⟨j, rain, y, hy, dry⟩ := (rain'.and (drought (d+R))).exists
    exact dry.not_ge (rain y hy)

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
