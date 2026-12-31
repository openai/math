module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Signal
import Mathlib.Analysis.Convex.Combination

/-!
# A magnet

A teacher for selling PG at width w, against a fixed avenue v.
Stores a horizon u approximating w with reserve to sell the well bumps;
a paid price f with charge routed through a fixed signal (ping).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Avenue Batch Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}

/-- A paid magnet along the axis, with a signal. -/
structure Magnet (v : Avenue A.D S) where
  X : A.Rig
  f : X.Notes
  u : S.Panel → ℝ
  q : ℝ
  ping : v.Spot → X.Notes

namespace Magnet

variable {v : Avenue A.D S} (m : Magnet v)
variable {p : Birch A} {e : A.Epoch} {μ : Set A.D.D → ℝ} {a : Aperture S}
variable {Y : A.Rig}

structure Shines (p : Birch A) (e : A.Epoch)
    (w : S.Panel → ℝ) (ε x δ : ℝ) : Prop where
  width : S.ValidWidth m.u
  spare : S.ValidWidth (w - m.u)
  fee : Rig.GoodFee m.u m.f
  rat : RealCoeff.Rational m.f
  q : Arcade.Allows (R := R) A.ceiling m.q
  gross : (1 - ε) * S.volume w ≤ S.volume m.u
  lo (y) : m.q ≤ Rig.value m.f y
  hi (y) : δ * Rig.value m.f y ≤ m.q
  small (y) : x * Rig.value m.f y ≤ ε
  ping : v.ping.Receipted (fun _ => A.ceiling) m.ping p
  signal {Y : A.Rig} (i : m.X.Arrow Y) (j)
    (pos : e.charge m.u (i.transplant.fee m.f) j ≠ 0) :
    ∃ k, m.q < Rig.value (i.transplant.fee (m.ping k)) ((e.seed Y).row j)

variable {m} {w : S.Panel → ℝ} {ε x δ : ℝ}

abbrev later (m : Magnet v) (i : m.X.Arrow Y) : Magnet v :=
  ⟨Y,i.transplant.fee m.f, m.u, m.q,fun k => i.transplant.fee (m.ping k)⟩

namespace Shines
variable (h : m.Shines p e w ε x δ)
include h

lemma later (sell : p.Sells e μ a) (i : m.X.Arrow Y) :
    (m.later i).Shines p e w ε x δ where
  width := h.width
  spare := h.spare
  fee := h.fee.pull e.armed i
  rat := (e.armed.policy.transfer i.move).rational h.rat
  q := h.q
  gross := h.gross
  lo y := by unfold Magnet.later; dsimp; rw [i.value]; exact h.lo _
  hi y := by unfold Magnet.later; dsimp; rw [i.value]; exact h.hi _
  small y := by unfold Magnet.later; dsimp; rw [i.value]; exact h.small _
  ping := h.ping.on sell i
  signal b j pos := by
    have v := h.signal (i.trans b) j
    rw [Rig.Arrow.transplant_trans] at v
    exact v pos

lemma signal_here (j) (pos : e.charge m.u m.f j ≠ 0) :
    ∃ i, m.q < Rig.value (m.ping i) ((e.seed m.X).row j) := by
  have k := h.signal (Rig.Arrow.refl m.X) j
  rw [Rig.Arrow.transplant_refl] at k
  exact k pos

lemma spare_weak (Y : A.Rig) {t : ℝ} (ht : t ≤ 1) :
    Y.farm.hrz w - t • Y.farm.hrz m.u ∈ Y.farm.special.gd.weak := by
  have eq : Y.farm.hrz w - t • Y.farm.hrz m.u =
      Y.farm.hrz (w-m.u) + (1-t) • Y.farm.hrz m.u := by
    rw [map_sub,sub_smul,one_smul]; abel
  rw [eq]
  exact add_mem (e.armed.width _ h.spare)
    (PointedCone.smul_mem _ (sub_nonneg.mpr ht) (e.armed.width _ h.width))

end Shines
end Magnet
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter _root_.Topology

variable {R : Roster} {S : Shape R}

lemma Avenue.nearby {w} (hw : S.ValidWidth w) :
    ∀ᶠ u in 𝓝 w, S.ValidWidth u := by
  refine eventually_all.mpr fun i => ?_
  have ct : Continuous (fun u : S.Panel → ℝ => fun j => u ⟨i,j⟩) :=
    continuous_pi fun j => continuous_apply _
  exact ct.continuousAt.eventually (hw i).eventually

/-- Uniform aperture for any fixed finite coast list at compact widths. -/
lemma tariff {n} (spots : Fin n → S.Coast) (a : Aperture S)
    {U : Set (S.Panel → ℝ)} (compact : IsCompact U) (valid : ∀ w ∈ U, S.ValidWidth w) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ Till.Cash k ∧ ∀ w ∈ U, ∃ t : Fin n → ℝ,
      (∀ i, 0 < t i) ∧ (∀ i, k ≤ t i * a.rate (spots i)) ∧
        S.ValidWidth (w - (∑ i, t i) • S.principal) := by
  let f (wk : (S.Panel → ℝ) × ℝ) :=
    wk.1 - (∑ i, wk.2 / a.rate (spots i)) • S.principal
  have ct : Continuous f := continuous_fst.sub
    ((continuous_finsetSum _ (fun _ _ => continuous_snd.div_const _)).smul continuous_const)
  have op : IsOpen (f ⁻¹' {w | S.ValidWidth w}) :=
    (isOpen_iff_mem_nhds.mpr fun _ h => Avenue.nearby h).preimage ct
  have sub : U ×ˢ {0} ⊆ f ⁻¹' {w | S.ValidWidth w} := by
    rintro ⟨w,x⟩ ⟨h,rfl : x = 0⟩
    simpa [f] using valid w h
  obtain ⟨_,V,_,hv,h1,h0,r⟩ :=
    generalized_tube_lemma compact isCompact_singleton op sub
  obtain ⟨b,hb,bv⟩ := exists_Ico_subset_of_mem_nhds
    (hv.mem_nhds (h0 (Set.mem_singleton 0))) (exists_gt _)
  obtain ⟨k,kp,kb⟩ := exists_rat_btwn (lt_min hb zero_lt_one)
  refine ⟨k,kp,(lt_min_iff.mp kb).2.le,.cast _,fun w hw =>
    ⟨fun i => k/a.rate (spots i), fun i => div_pos kp (a.pos _),
      fun i => (div_mul_cancel₀ _ (a.pos (spots i)).ne').symm.le,
      r (a := (w,k)) ⟨h1 hw,bv ⟨kp.le,(lt_min_iff.mp kb).1⟩⟩⟩⟩

lemma Avenue.find_width {D : Setting R} (v : Avenue D S) (a : Aperture S)
    {w} (hw : S.ValidWidth w) : ∃ k, 0 < k ∧ v.Width a w k := by
  obtain ⟨k,kp,-,-,s⟩ := tariff v.depot a (U := {w}) isCompact_singleton (by simpa)
  exact ⟨k,kp,s w rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Avenue Batch Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}

/-- Correcting aperture damage relative to the volume. -/
def Defrost (v : Avenue A.D S) (δ C : ℝ) (w : S.Panel → ℝ) : Prop :=
  ∀ i, (1 / R.wellVol (v.depot i).stab) / S.dim.factorial
    ≤ δ^(S.dim+1) * C * S.volume w

/-- Support for PG. -/
structure Ice (p : Birch A) (e : A.Epoch) (μ : Set A.D.D → ℝ) (a : Aperture S)
    (v : Avenue A.D S) (r s κ C δ : ℝ) (w : S.Panel → ℝ) : Prop where
  sell : p.Sells e μ a
  mirrors : p.Mirrors
  nonneg (U) : U ∈ A.D.plaques.large → 0 ≤ μ U
  det (X) : (e.seed X).Detailed
  keys : A.Klavier
  valid : S.ValidWidth w
  tariff : v.Width a w κ
  sound : v.Sound r s A.ceiling
  kp : 0 < κ
  kle : κ ≤ 1
  cash : Till.Cash κ
  warm : 0 < δ
  wind : δ ≤ 1
  wad : Till.Cash δ
  loss : 0 ≤ C
  loss_adj : Defrost v δ C w

namespace Ice

variable {p : Birch A} {e : A.Epoch} {μ : Set A.D.D → ℝ} {a : Aperture S}
variable {v : Avenue A.D S} {r s κ C δ : ℝ} {w : S.Panel → ℝ}
variable {m : Magnet v} {ε x : ℝ}

variable (i : Ice p e μ a v r s κ C δ w) (h : m.Shines p e w ε x δ)

variable {I : Type} [Fintype I] {b : v.Batch I} (hb : b.Valid)

include i h hb
lemma cost {late : v.Spot → m.X.Notes} (miss : b.miss.Receipted (fun _ => m.q) late p) :
    (e.seed m.X).delta A.depth (m.X.farm.hrz w) 0 (price late (fun _ => κ)) * (S.dim + 1 : ℝ)
      ≤ ((δ*κ)*m.q) * ((δ*κ)^S.dim * (C * b.loss μ * S.volume w)) := by
  have j : v.plain.w.jacobian = 1 := by simp [Shape.Depths.jacobian,Avenue.plain]
  have pay := miss.pay i.sell hb.miss i.sound.toValid.plain w (fun _ => κ)
  change (e.seed m.X).delta _ _ _ _ = _ at pay
  erw [pay]
  rw [Finset.sum_mul, Batch.loss, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Basin.energy,Basin.mass]
  change μ (b.missed n) / R.wellVol (v.depot n).stab * m.q * κ^(S.dim+1) /
    (S.dim+1).factorial / v.plain.w.jacobian * _ ≤ _
  rw [j,div_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_comm _ (Nat.cast S.dim.factorial), ← div_div, div_mul_cancel₀ _ (by positivity)]
  have qp := h.q.2.1
  have kp := i.kp
  have nn := i.nonneg (b.missed n) (hb.miss.ok n).1
  convert mul_le_mul_of_nonneg_left (i.loss_adj n)
    (show 0 ≤ μ (b.missed n) * m.q * κ^(S.dim+1) by positivity) using 1
  · ring
  · rw [mul_pow,pow_succ,pow_succ]
    ring

lemma winners
    {late : v.Spot → m.X.Notes} (miss : b.miss.Receipted (fun _ => m.q) late p)
    (sh : Glean e m.u w m.f (price late (fun _ => κ)) (δ*κ) ((δ*κ)*m.q))
    {d l : ℝ} {f g : I → m.X.Notes}
    (rc₃ : b.Receipted (fun _ => 3*d) f p) (rc₄ : b.Receipted (fun _ => 4*d) g p)
    (pos : 0 < d) (nn : 0 ≤ l) (fits : ∀ k j, 4*d * v.w k j ≤ m.q) :
    ∃ W : Finset (e.seed m.X).ι,
      (∀ j ∈ W, d*l ≤ Rig.value (price g (fun _ => l) - price f (fun _ => l))
        ((e.seed m.X).row j)) ∧
      (1 - ε - C * b.loss μ) * S.volume w ≤ ∑ j ∈ W, e.charge m.u m.f j := by
  let P := e.charge m.u m.f
  let c := e.seed m.X
  let T := Finset.univ.filter fun j => P j ≠ 0
  let L := T.filter fun j => κ*m.q ≤ Rig.value (price late (fun _ => κ)) (c.row j)
  classical
  let sub : L ⊆ T := Finset.filter_subset ..
  have qp := h.q.2.1
  refine ⟨T \ L, ?_, ?_⟩
  · intro j hj
    have tj := (Finset.mem_sdiff.mp hj).1
    obtain ⟨k,high⟩ := h.signal_here j (Finset.mem_filter.mp tj).2
    refine (Birch.Mirrors.jump i.mirrors i.sell qp.le fits (h.ping k) miss rc₃ rc₄ pos.le nn
      i.kp.le (c.row j) high).resolve_left fun hh => ?_
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨tj,hh⟩)
  · have paid : ∑ j ∈ T, P j = S.volume m.u :=
      (Finset.sum_subset (Finset.subset_univ T)
        (fun _ m n => of_not_not fun ne => n (Finset.mem_filter.mpr ⟨m,ne⟩))).trans
          (e.harvest m.u m.f)
    have tp := mul_pos i.warm i.kp
    have le : ∑ j ∈ L, P j ≤ C * b.loss μ * S.volume w := by
      apply (mul_le_mul_iff_right₀ (pow_pos tp S.dim)).mp
      apply (mul_le_mul_iff_right₀ (mul_pos tp qp)).mp
      refine le_trans (sh _ fun j hj => ⟨mul_le_mul_of_nonneg_left (h.lo _) tp.le, ?_⟩)
        (i.cost h hb miss)
      rw [mul_comm δ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h.hi _) i.kp.le).trans (Finset.mem_filter.mp hj).2
    rw [sub_mul]
    calc
      _ ≤ S.volume m.u - ∑ j ∈ L, P j := sub_le_sub h.gross le
      _ = _ := by rw [← paid, ← Finset.sum_sdiff sub, add_sub_cancel_right]

omit h hb [Fintype I] in
lemma plain : v.plain.Sound A.ceiling 1 A.ceiling :=
  i.sound.toValid.plain_sound (div_pos A.positive (by norm_num))

lemma next {late : v.Spot → m.X.Notes} (miss : b.miss.Receipted (fun _ => m.q) late p) :
    ∃ Y, ∃ j : m.X.Arrow Y,
      Glean e m.u w (m.later j).f
        (price (fun i => j.transplant.fee (late i)) (fun _ => κ))
        (δ*κ) ((δ*κ)*m.q) := by
  have bad : Rig.GoodFee ((1:ℝ) • w) (price late (fun _ => κ)) :=
    -- NB 1 real
    miss.goodFee i.sell hb.miss i.plain i.tariff zero_lt_one
      (fun _ => i.kp.le) (by simp)
  rw [one_smul] at bad
  obtain ⟨Y,j,g⟩ := glean i.keys i.det i.valid h.fee bad h.rat
    (miss.rational i.sell fun _ => i.cash)
    (i.wad.mul i.cash) (mul_nonneg i.warm.le i.kp.le)
    (h.spare_weak _ ((mul_le_of_le_one_left i.kp.le i.wind).trans i.kle))
    (mul_nonneg (mul_nonneg i.warm.le i.kp.le) h.q.2.1.le)
  exact ⟨Y,j,by rw [price_on]; exact g⟩

end Ice
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

end
end

/-!
# Profit on the selector

Paper 4. Passage from teachers to aperture PG. Clay layers:
* The given magnet pitch is shipped to give a starting offer. The reserve
  (horizontal) gives room for bumps.
* For a batch, realize its wells and a suitable shallow "bad" batch.
  Pass to a refinement after the bad well clip.
* Pay by a move between two profitable realizations with bumps. In each
  mixed entry of the energy difference we can emulate at least the magnet
  charge.
* Most of the magnet charge sees the full move, by the capacity loss bound
  `winners` of the magnet.

So there is no loss in the target gain besides batch damage and volume
approximation. This allows selectors to be chosen independently of the batch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Ice
open AG Avenue Batch Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
variable {p : Birch A} {e : A.Epoch} {μ : Set A.D.D → ℝ} {a : Aperture S}
variable {v : Avenue A.D S} {r s κ C δ : ℝ} {w : S.Panel → ℝ}
variable {m : Magnet v} {ε x k : ℝ}
variable {Z : Type*} {g : Arcade A.D S Z} {send : (X : A.Rig) → X.Notes →ₗ[ℝ] (Z → ℝ)}
variable {I : Type} [Fintype I] {b : v.Batch I} {d l : ℝ}
variable (i : Ice p e μ a v r s κ C δ w) (ac : g.Active p e μ w send)
variable (hx : 0 < x) (h : m.Shines p e w ε x δ)
variable (wid : v.Width a (w - m.u) k)

private def Profit (m : Magnet v) (g : Arcade A.D S Z)
    (send : (X : A.Rig) → X.Notes →ₗ[ℝ] (Z → ℝ)) (C ε x : ℝ)
    (b : v.Batch I) (d l : ℝ) : Prop :=
  ∃ e₃ e₄,
    g.earns x (send _ (x • m.f) + b.all g.well (3*d) l) e₃ ∧
    g.earns x (send _ (x • m.f) + b.all g.well (4*d) l) e₄ ∧
    g.goal b C ε x d l ≤ e₄ - e₃

include ac in
private lemma transport {Y} (j : m.X.Arrow Y) :
    Profit (m.later j) g send C ε x b d l → Profit m g send C ε x b d l := by
  have eq : send _ (x • (m.later j).f) = send _ (x • m.f) := by
    rw [map_smul,map_smul]
    exact congrArg _ (ac.pull j _)
  unfold Profit
  rw [eq]
  exact id

include i hx h wid

private lemma spice (hb : b.Valid) (hl : l ∈ Set.Ioc 0 (s*k*x))
    {d f} (rc : b.Receipted (X := m.X) (fun _ => d) f p) :
    let z := x • m.f + price f (fun _ => l)
    Rig.GoodFee (x • w) z ∧
    Rig.cropLine (x • w) z - x • Rig.cropLine m.u m.f ∈ m.X.farm.special.gd.weak := by
  have bill := rc.goodFee i.sell hb i.sound wid hx (fun _ => hl.1.le) (fun _ => hl.2)
  rw [smul_sub] at bill
  obtain ⟨whole,dom⟩ := bill.above (h.fee.smul hx.le)
  rw [map_smul _ x m.u,map_smul _ x m.f,← smul_sub] at dom
  exact ⟨whole,dom⟩

include ac

private lemma profit_here (hb : b.Valid) (pos : 0 < d) (hl : l ∈ Set.Ioc 0 (s*k*x))
    {late : v.Spot → m.X.Notes} (miss : b.miss.Receipted (fun _ => m.q) late p)
    (sh : Glean e m.u w m.f (price late (fun _ => κ)) (δ*κ) ((δ*κ)*m.q))
    {f f' : I → m.X.Notes}
    (rc₃ : b.Receipted (fun _ => 3*d) f p) (rc₄ : b.Receipted (fun _ => 4*d) f' p)
    (fits : ∀ k j, 4*d * v.w k j ≤ m.q) :
    Profit m g send C ε x b d l := by
  obtain ⟨W,jump,mass⟩ := i.winners h hb miss sh rc₃ rc₄ pos hl.1.le fits
  obtain ⟨fee₃,dom₃⟩ := i.spice hx h wid hb hl rc₃
  obtain ⟨fee₄,dom₄⟩ := i.spice hx h wid hb hl rc₄
  unfold Profit Avenue.Batch.all
  rw [← ac.price_send rc₃, ← ac.price_send rc₄, ← map_add, ← map_add]
  refine ⟨_,_, ac.earns hx fee₃.nn fee₃.earn, ac.earns hx fee₄.nn fee₄.earn, ?_⟩
  let crop := e.seed m.X
  let hor := m.X.farm.hrz (x • w)
  let z₃ := x • m.f + price f (fun _ => l)
  let z₄ := x • m.f + price f' (fun _ => l)
  change _ ≤ g.scale * crop.delta A.depth hor 0 z₄ -
      g.scale * crop.delta A.depth hor 0 z₃
  have hd : crop.Detailed := i.det _
  rw [← mul_sub, ← hd.toHonest.delta_trans _ _ _ z₃ z₄, add_sub_cancel_left,
    Arcade.goal, ac.labels, ac.gross]
  have diff : z₄ - z₃ = price f' (fun _ => l) - price f (fun _ => l) := add_sub_add_left_eq_sub ..
  calc
    _ = g.scale * (d*l*x^S.dim*((1-ε-C*b.loss μ)*S.volume w)) := by ring
    _ ≤ g.scale * (d*l*x^S.dim*∑ j ∈ W, e.charge m.u m.f j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass
        (mul_nonneg (mul_nonneg pos.le hl.1.le) (pow_nonneg hx.le _))) ac.scale
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ac.scale
      rw [← e.seedDim m.X]
      apply hd.delta_dom fee₃.earn fee₄.earn _ W _ h.fee.earn hx.le
      · exact fun _ _ y _ => ⟨GD.mem_weak_iff.mp dom₃ y, GD.mem_weak_iff.mp dom₄ y⟩
      · intro j
        rw [diff]
        exact Birch.Mirrors.nonneg i.mirrors i.sell rc₃ rc₄ pos.le hl.1.le _
      · intro j hj
        rw [diff]
        exact jump j hj

private lemma profit_after (hb : b.Valid) (pos : 0 < d) (hl : l ∈ Set.Ioc 0 (s*k*x))
    {late : v.Spot → m.X.Notes} (miss : b.miss.Receipted (fun _ => m.q) late p)
    {f f' : I → m.X.Notes}
    (rc₃ : b.Receipted (fun _ => 3*d) f p) (rc₄ : b.Receipted (fun _ => 4*d) f' p)
    (fits : ∀ k j, 4*d * v.w k j ≤ m.q) :
    Profit m g send C ε x b d l := by
  obtain ⟨Y,j,sh⟩ := i.next h hb miss
  apply transport ac j
  exact i.profit_here ac hx (h.later i.sell j) wid hb pos hl
    (miss.on i.sell j) sh (rc₃.on i.sell j) (rc₄.on i.sell j) fits

private lemma profit (hb : b.Valid)
    (allow₃ : Arcade.Allows (R := R) r (3*d))
    (allow₄ : Arcade.Allows (R := R) r (4*d))
    (pos : 0 < d) (hl : l ∈ Set.Ioc 0 (s*k*x))
    (fits : ∀ k j, 4*d * v.w k j ≤ m.q) :
    Profit m g send C ε x b d l := by
  have := e.armed.atTop_many
  obtain ⟨Y, ⟨j⟩, ⟨_,miss⟩, ⟨_,rc₃⟩, _,rc₄⟩ := ((eventually_ge_atTop m.X).and
    ((receipts hb.miss i.plain i.sell (fun _ => h.q)).and
      ((receipts hb i.sound i.sell (fun _ => allow₃)).and
        (receipts hb i.sound i.sell (fun _ => allow₄))))).exists
  apply transport ac j
  exact i.profit_after ac hx (h.later i.sell j) wid hb pos hl miss rc₃ rc₄ fits

omit wid in
lemma voucher :
    ∃ f t k, g.Voucher v r C ε x f t k := by
  obtain ⟨k,kp,wid⟩ := v.find_width a h.spare
  have pos := i.sound.pos
  have ap := i.sound.room
  have qp := h.q.2.1
  let z := A.ceiling
  have qz : m.q ≤ z := h.q.2.2
  have zp : 0 < z := qp.trans_le qz
  let t := (m.q / z) * r
  have tr : t ≤ r := mul_le_of_le_one_left ap.le ((div_le_one zp).mpr qz)
  refine ⟨send _ (x • m.f), t, s*k*x,
    ?_, mul_pos (div_pos qp zp) ap, tr, by positivity, ?_, ?_, ?_⟩
  · apply ac.range
    intro y
    rw [map_smul,smul_eq_mul,mul_left_comm]
    exact ⟨mul_nonneg hx.le (mul_nonneg A.positive.le (h.fee.nn _)),h.small _⟩
  · have a : Rig.GoodFee w m.f := by
      simpa using ((Rig.GoodFee.zero h.spare e.armed).above h.fee).1
    exact ac.offer hx (a.smul hx.le)
  · intro _ _ b hb d l ok
    exact ac.offer_blend i.sell hb i.sound wid hx ok (h.fee.smul hx.le)
  · intro _ _ b hb d l ok hl
    obtain ⟨⟨n,eq⟩,dp,dt⟩ := ok
    have four : 4*d ≤ t := by linarith only [dt]
    refine i.profit ac hx h wid hb
      ⟨⟨3*n,by rw [eq,← mul_assoc]; norm_cast⟩, by positivity, by linarith only [four,tr,dp]⟩
      ⟨⟨4*n,by rw [eq,← mul_assoc]; norm_cast⟩, by positivity, four.trans tr⟩ dp hl fun j k => ?_
    refine (mul_le_mul_of_nonneg_right four (pos.le.trans (i.sound.lo j k))).trans ?_
    unfold t
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (i.sound.hi _ _) (div_pos qp zp).le).trans_eq
      (div_mul_cancel₀ _ zp.ne')

omit hx h wid in
lemma prize (magnets : ∀ ε x : ℝ, 0 < ε → 0 < x →
      ∃ m : Magnet v, m.Shines p e w ε x δ) :
    g.Prize v r (s*κ) C where
  valid := i.sound.toValid
  depth := i.sound.room
  slope := mul_pos i.sound.pos i.kp
  loss := i.loss
  pack hb _ hx _ _ ok := ac.pack i.sell hb i.sound i.tariff hx ok
  selector hx hε := by
    obtain ⟨m,h⟩ := magnets _ _ hε hx
    exact i.voucher ac hx h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Ice

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}

structure Plaza (S : Shape R) where
  count : ℕ
  coast : Fin count → S.Coast
  apart : Pairwise (fun i j => (coast i).Apart (coast j))
  δ : ℝ
  pos : 0 < δ
  le_one : δ ≤ 1
  cash : Till.Cash δ

namespace Plaza

variable (P : Plaza S)

def ave (D : Setting R) (v : S.Depths) : Avenue D S := ⟨P.count,P.coast,v⟩

structure Live (a : Aperture S) (U : Set (S.Panel → ℝ))
    (p : Birch A) (e : A.Epoch) (μ : Set A.D.D → ℝ) : Prop where
  sell : p.Sells e μ a
  mirrors : p.Mirrors
  nonneg (V) : V ∈ A.D.plaques.large → 0 ≤ μ V
  det (X) : (e.seed X).Detailed
  keys : A.Klavier
  magnets : ∀ v w, w ∈ U → ∀ ε x, 0 < ε → 0 < x →
    ∃ m : Magnet (P.ave A.D v), m.Shines p e w ε x P.δ

def Illuminates (r : Reservoir) (a : Aperture S) (U : Set (S.Panel → ℝ)) : Prop :=
  ∀ ⦃A : Ordnance S⦄, A.Tuned →
    ∀ ⦃ν e⦄, r.accept (A := A) ν e →
      ∀ ⦃μ⦄, Setting.Trace.Amounts ν μ → ∃ p, P.Live a U p e μ

variable {a : Aperture S} {r : Reservoir} {U : Set (S.Panel → ℝ)}

private lemma freeze (compact : IsCompact U) (valid : ∀ w ∈ U, S.ValidWidth w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i w, w ∈ U →
      (1 / R.wellVol (P.coast i).stab) / S.dim.factorial
        ≤ P.δ^(S.dim+1) * C * S.volume w := by
  let f (w : S.Panel → ℝ) := P.δ^(S.dim+1) * S.volume w
  let m (i) := (1 / R.wellVol (P.coast i).stab) / S.dim.factorial
  obtain ⟨b,hb⟩ := (Set.finite_range m).bddAbove
  have ct : Continuous f := by
    unfold f Shape.volume
    fun_prop
  have pos (w) (hw : w ∈ U) : 0 < f w :=
    mul_pos (pow_pos P.pos _) (S.volume_pos (fun j => (valid w hw j.1).pos _))
  have c : ContinuousOn (fun w => b / f w) U :=
    continuousOn_const.div ct.continuousOn (fun w hw => (pos w hw).ne')
  obtain ⟨c₀,h₀⟩ := (compact.image_of_continuousOn c).bddAbove
  refine ⟨max c₀ 0,le_max_right ..,fun i w hw =>
    le_trans (show m i ≤ b from hb (Set.mem_range_self i)) ?_⟩
  rw [mul_comm (_ ^ _),mul_assoc]
  exact (div_le_iff₀ (pos w hw)).mp (le_trans (h₀ (Set.mem_image_of_mem _ hw)) (le_max_left ..))

private lemma limit (v : S.Depths) :
    ∃ b : ℝ, 0 < b ∧ ∀ i j, b * v i j ≤ A.ceiling := by
  let f (x : (i : R.I) × (S.profile i).BoxIdx) := v x.1 x.2
  obtain ⟨c,h⟩ := (Set.finite_range f).bddAbove
  have cp : 0 < max c 1 := one_pos.trans_le (le_max_right ..)
  have zp : 0 < A.ceiling := div_pos A.positive (by norm_num)
  refine ⟨A.ceiling / max c 1,div_pos zp cp, fun i j =>
    (mul_le_mul_of_nonneg_left ((show v i j ≤ c from h ⟨⟨i,j⟩,rfl⟩).trans (le_max_left ..))
      (div_pos zp cp).le).trans_eq (div_mul_cancel₀ _ cp.ne')⟩

variable {P}

lemma Illuminates.shines (h : P.Illuminates r a U)
    (compact : IsCompact U) (valid : ∀ w ∈ U, S.ValidWidth w) :
    ∃ d : Depot S, d.Valid ∧ r.Shines a d U := by
  obtain ⟨κ,kp,kle,cash,wide⟩ := tariff P.coast a compact valid
  obtain ⟨C,cp,loss⟩ := P.freeze compact valid
  refine ⟨⟨P.count,P.coast,κ,C⟩,⟨P.apart,kp,cp⟩, ?_⟩
  intro A tn ν e acc μ am
  obtain ⟨p,live⟩ := h tn acc am
  refine ⟨p,live.sell, ?_⟩
  intro w hw v native rat s sp lo
  obtain ⟨b,bp,hi⟩ := limit (A := A) v
  have sound : (P.ave A.D v).Sound b s A.ceiling :=
    ⟨⟨P.apart,native,rat⟩,sp,lo,bp,hi⟩
  have ice : Ice p e μ a (P.ave A.D v) b s κ C P.δ w :=
    ⟨live.sell, live.mirrors, live.nonneg, live.det, live.keys, valid w hw,
      wide w hw, sound, kp, kle, cash, P.pos, P.le_one, P.cash, cp, fun i => loss i w hw⟩
  exact ⟨b,bp,hi,fun _ _ ac => ice.prize ac (live.magnets _ _ hw)⟩

end Plaza
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
end

/-!
# A plaid of widths

Finite width palette, over a compact set. Mixes suffice to sell for
all its widths with a reserve. Paper 4, teachers for PG.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open Set Filter _root_.Topology

variable {R : Roster} (S : Shape R)

def Swatch (w : S.Panel → ℝ) : Prop :=
  S.ValidWidth w ∧ ∀ j, Till.Cash (w j)

structure Plaid where
  colors : Finset (S.Panel → ℝ)
  ne : colors.Nonempty
  good : ∀ w ∈ colors, S.Swatch w

namespace Plaid
variable {S} (P : Plaid S)

abbrev B := {u // u ∈ P.colors}

instance : Nonempty P.B := ⟨⟨_,P.ne.choose_spec⟩⟩

def mix (m : P.B → ℝ) := ∑ b, m b • b.val

structure Paints (m : P.B → ℝ) : Prop where
  nn : ∀ b, 0 ≤ m b
  mass : ∑ b, m b = 1
  cash : ∀ b, Till.Cash (m b)

def Admits (w : S.Panel → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m, P.Paints m ∧
    S.ValidWidth (P.mix m) ∧ S.ValidWidth (w - P.mix m) ∧
      (1 - ε) * S.volume w ≤ S.volume (P.mix m)

private lemma cell {a b : ℚ} :
    Ioo (a : ℝ) b ⊆ closure (convexHull ℚ {(a : ℝ), (b:ℝ)}) := by
  intro x hx
  refine mem_closure_iff.mpr fun o op ox => ?_
  obtain ⟨_,⟨ho,ht⟩,q,rfl⟩ := mem_closure_iff.mp
    (Rat.denseRange_cast x) _ (op.inter isOpen_Ioo) ⟨ox,hx⟩
  refine ⟨_,ho, ?_⟩
  have aq : a ≤ q := by exact_mod_cast ht.left.le
  have qb : q ≤ b := by exact_mod_cast ht.right.le
  have seg : q ∈ segment ℚ a b := by rw [segment_eq_Icc (aq.trans qb)]; exact ⟨aq,qb⟩
  obtain ⟨s,t,s0,t0,e,rfl⟩ := seg
  rw [convexHull_pair]
  exact ⟨s,t,s0,t0,e, by simp [Rat.smul_def]⟩

private def Covers (U : Set (S.Panel → ℝ)) : Prop :=
  ∃ T : Set (S.Panel → ℝ), T.Nonempty ∧ T.Finite ∧ (∀ u ∈ T, S.Swatch u) ∧
    ∀ w ∈ U, closure (convexHull ℚ T) ∈ 𝓝 w

private lemma localCover {w} (hw : S.ValidWidth w) :
    ∃ U ∈ 𝓝 w, Covers U := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (Avenue.nearby hw)
  rw [ball_pi _ pos] at sub
  choose a alo ahi using fun j => exists_rat_btwn (sub_lt_self (w j) pos)
  choose b blo bhi using fun j => exists_rat_btwn (lt_add_of_pos_right (w j) pos)
  let T := univ.pi fun j => {(a j : ℝ), (b j:ℝ)}
  let U := univ.pi fun j => Ioo (a j : ℝ) (b j)
  have op : IsOpen U := isOpen_set_pi (finite_univ) (fun _ _ => isOpen_Ioo)
  refine ⟨U,op.mem_nhds (fun j _ => ⟨ahi j,blo j⟩), T,
    ⟨fun j => a j, fun j _ => by simp⟩, Finite.pi (fun _ => by simp), ?_, ?_⟩
  · intro u hu
    have each (j) : u j = (a j : ℝ) ∨ u j = (b j : ℝ) := hu j (mem_univ _)
    refine ⟨sub (fun j _ => ?_),fun j => ?_⟩
    · simp only [Real.ball_eq_Ioo]
      rcases each j with e|e <;> rw [e]
      · exact ⟨alo _, (ahi j).trans (lt_add_of_pos_right _ pos)⟩
      · exact ⟨(sub_lt_self _ pos).trans (blo j), bhi _⟩
    · rcases each j with e|e <;> exact ⟨_,e.symm⟩
  · intro x hx
    refine mem_of_superset (op.mem_nhds hx) ?_
    unfold T
    rw [convexHull_pi, closure_pi_set]
    exact fun _ h j hj => cell (h j hj)

private lemma cover {U : Set (S.Panel → ℝ)} (compact : IsCompact U)
    (valid : ∀ w ∈ U, S.ValidWidth w) :
    Covers U := by
  refine compact.induction_on (p := Covers) ?_ ?_ ?_ ?_
  · obtain ⟨_,_,T,ne,fin,good,_⟩ := localCover S.valid_principal
    exact ⟨T,ne,fin,good,by simp⟩
  · rintro _ _ h ⟨T,ne,fin,good,incl⟩
    exact ⟨T,ne,fin,good,fun _ hx => incl _ (h hx)⟩
  · rintro _ _ ⟨T,ne,fin,good,incl⟩ ⟨V,-,fin',good',incl'⟩
    refine ⟨T ∪ V,ne.mono subset_union_left, fin.union fin',
      fun x h => Or.elim h (good x) (good' x), ?_⟩
    rintro x (hx|hx)
    · exact mem_of_superset (incl x hx)
        (closure_mono (convexHull_mono subset_union_left))
    · exact mem_of_superset (incl' x hx)
        (closure_mono (convexHull_mono subset_union_right))
  · intro w hw
    obtain ⟨t,n,p⟩ := localCover (valid w hw)
    exact ⟨t,mem_nhdsWithin_of_mem_nhds n,p⟩

private lemma blend {u} (hu : u ∈ convexHull ℚ (P.colors : Set _)) :
    ∃ m, P.Paints m ∧ P.mix m = u := by
  obtain ⟨f,nn,mass,eq⟩ := Finset.mem_convexHull.mp hu
  let m (b : P.B) := (f b.val : ℝ)
  refine ⟨m,⟨(fun b => Rat.cast_nonneg.mpr (nn b b.2)),?_,fun _ => .cast _⟩, ?_⟩
  · unfold m
    rw [← Rat.cast_sum]
    exact_mod_cast (Finset.sum_attach P.colors f).trans mass
  · rw [Finset.centerMass_eq_of_sum_1 _ _ mass] at eq
    unfold mix m
    simp only [Rat.cast_smul_eq_qsmul]
    exact (Finset.sum_attach _ (fun x => f x • x)).trans eq

private lemma use_palette {w} (hw : S.ValidWidth w)
    (hh : closure (convexHull ℚ (P.colors : Set _)) ∈ 𝓝 w) :
    P.Admits w := by
  intro ε hε
  let L := {u | S.ValidWidth u ∧ (1 - ε)*S.volume w < S.volume u}
  have ov : IsOpen {u | S.ValidWidth u} :=
    isOpen_iff_mem_nhds.mpr fun _ h => Avenue.nearby h
  have vol : Continuous S.volume := by unfold volume; fun_prop
  have ol : IsOpen L := ov.inter (isOpen_lt continuous_const vol)
  have nl : L ∈ 𝓝 w := ol.mem_nhds ⟨hw, mul_lt_of_lt_one_left
    (S.volume_pos fun j => (hw _).pos _) (sub_lt_self _ hε)⟩
  let Rw := {u | S.ValidWidth (w - u)}
  have orw : IsOpen Rw := ov.preimage (continuous_const.sub continuous_id)
  have ct : Tendsto (fun t : ℝ => w - t • w) (𝓝 0) (𝓝 w) := by
    have k := (show Continuous (fun t : ℝ => w - t • w) by fun_prop)
    simpa using k.tendsto 0
  obtain ⟨b,bp,p⟩ := exists_Ico_subset_of_mem_nhds (ct (inter_mem nl hh)) (exists_gt _)
  obtain ⟨t,tp,tb⟩ := exists_between bp
  let x := w - t • w
  have high : x ∈ L ∩ closure (convexHull ℚ (P.colors : Set _)) := p ⟨tp.le,tb⟩
  have rx : S.ValidWidth (w - x) := by simpa [x] using hw.smul tp
  obtain ⟨u,⟨⟨val,lv⟩,spare⟩,hull⟩ := mem_closure_iff.mp high.2 _ (ol.inter orw) ⟨high.1,rx⟩
  obtain ⟨m,paints,rfl⟩ := P.blend hull
  exact ⟨m,paints,val,spare,lv.le⟩

lemma choose {U : Set (S.Panel → ℝ)} (compact : IsCompact U)
    (valid : ∀ w ∈ U, S.ValidWidth w) :
    ∃ P : Plaid S, ∀ w ∈ U, P.Admits w := by
  obtain ⟨T,ne,fin,good,incl⟩ := cover compact valid
  let P : Plaid S := ⟨fin.toFinset,by simpa using ne, fun _ hu => good _ (by simpa using hu)⟩
  refine ⟨P, fun w hw => P.use_palette (valid w hw) ?_⟩
  simpa [P] using incl w hw

end Plaid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
