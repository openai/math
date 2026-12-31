module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Lantern
import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Canopy.Covers.PleatGlow
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Pinch
import OAI.NumberTheory.Langlands.Mark.Exists

/-!
# Arbitrage for a lamp

Using the arithmetic coupon at some offset on a finite mesh.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)

open ArithmeticIntersections Packet Mark Section Pressure

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)

open Lab EN _root_.Filter _root_.Topology

variable {W} [HaveMarker] [Fam.BasicAPI] {S : Roll K}
  (H : W.Booth (C.surface S n)) (heat : Heat W.Ext) (d : PosReal)

variable {b H heat d} [Annuli.Pricer] [Port.Observe] [E.R.Ambient]
  (hb : b.Valid) (hd : b.Descends C.mask (C.F n) n)
  (hw : W.Aligned) (hs : s.spindle.Valid E.pal Set.univ 1)
  {Z : b.Panels s} (hz : Z.Aligned W heat d)

include hb hd hw hs hz

omit [Fam.BasicAPI] in
lemma Canopy.Covers.slip {M} (hm : 0 < M) {q : Mark.Place (b.row n M)}
    {L : b.Canopy W} {f R} (hl : L.Covers (b.waves W heat d q) f R)
    {a θ} (ha : 0 ≤ a) (ht : R ≤ θ) :
    ∀ᶠ p in Pack.outward, W.slip (L.pleat a θ) p =
      quote s.spindle (b.bars (C.F n)) (Z.passive n M) a θ p.size f := by
  obtain ⟨t,ht',hs'⟩ := (L.pleat a θ).exists_based W.standardExt
  filter_upwards [Pack.fresh_outward ht'] with p hp
  rw [World.slip,hl.slim hb ha ht ht' hs' hp,hz.gauge_glow hw hb hd hs hm]

variable (wd : H.Withdraws)
include wd

omit [Fam.BasicAPI] in
lemma Canopy.Covers.get_payout {M} (hm : 0 < M) {q : Mark.Place (b.row n M)}
    {L : b.Canopy W} {f R} (hl : L.Covers (b.waves W heat d q) f R)
    {a} (ha : 0 ≤ a) (kn : ∀ θ, R ≤ θ → H.Knit (L.pleat a θ) (L.blind.pleat a θ))
    {mesh : Finset ℝ} {Bnd : ℝ}
    (hmsh : ∀ᶠ w in atTop, ∃ θ ∈ mesh, R ≤ θ ∧
      quote s.spindle (b.bars (C.F n)) (Z.passive n M) a θ w f -
        quote s.spindle (b.bars (C.F n)) (Z.passive n M) a θ w 0 ≤ Bnd) :
    ∃ θ, R ≤ θ ∧ -Bnd ≤ H.payout (L.pleat a θ) (L.blind.pleat a θ) := by
  by_contra! fail
  let g := quote s.spindle (b.bars (C.F n)) (Z.passive n M) a
  have all : ∀ᶠ p in Pack.outward, ∀ θ ∈ mesh, R ≤ θ →
      Bnd < g θ p.size f - g θ p.size 0 := by
    rw [eventually_all_finset]
    intro θ _
    rw [eventually_all]
    intro hθ
    filter_upwards [(wd (kn θ hθ)).eventually (gt_mem_nhds (fail θ hθ)),
      hl.slip hb hd hw hs hz hm ha hθ, hl.blind.slip hb hd hw hs hz hm ha hθ]
      with p hp e e'
    unfold g
    rw [← e, ← e']
    simpa using (neg_lt_neg hp).trans_le (neg_sub _ _).le
  obtain ⟨p,h,θ,hm,hθ,le⟩ := (all.and (Pack.size_outward.eventually hmsh)).exists
  exact le.not_gt (h θ hm hθ)

variable [E.Regular] [E.R.Full] [StabilizeAPI] [Coupon]

lemma Lantern.bound [ReplicaAPI]
    (hn : 0 < n) (hc : C.Quality D.ℓ)
    (hk : (H.kit heat).Valid)
    (hp : (H.kit heat).engine.Pays d) (h : b.Lantern H heat d) :
    -b.budget ≤ ((H.kit heat).engine.repl d).pay ⟨(b.lamp C S n).script,0⟩ := by
  apply le_of_forall_pos_le_add
  intro ε he
  rw [← sub_le_iff_le_add]
  apply ge_of_tendsto (tendsto_lampPay hb hp)
  obtain ⟨δ,hδ,kn⟩ := h _ (half_pos he)
  obtain ⟨R,clip,η,hη,reb⟩ := ((eventually_clip (pow_pos hδ 2)).and
    (Coupon.rebate hb hn hd (C.mask_le_F _) (C.hue_le_F _) hc.hue
      (hb.pattern _ hd) hs hz.basic hz.tag hz.bound _ (half_pos he))).exists
  obtain ⟨f,hf,fin,hf'⟩ := clip η hη
  have pow : Tendsto (fun k : ℕ => (2:ℕ)^k) UFrame.omega.f atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).mono_left UFrame.omega_le_atTop
  filter_upwards [pow.eventually (reb f hf fin)] with k hk'
  let s := repScale d k
  have hs' : 0 < s := repScale_pos d k
  let a := s⁻¹
  have ha : 0 < a := inv_pos.mpr hs'
  have hm : 0 < 2^k := by positivity
  let p : Mark.Place (rep k (b.lab n)) := Classical.ofNonempty
  obtain ⟨L,hl⟩ := Canopy.exists_covers hk hz hm (b.flat p) hf fin
  specialize kn k p hl (fun i => by
    rw [(hl.images i).dist,hl.law]
    exact (Real.sqrt_le_iff).mpr ⟨hδ.le,hf'⟩)
  obtain ⟨_,msh⟩ := hk' a ha
  obtain ⟨θ,hθ,bnd⟩ := hl.get_payout hb hd hw hs hz wd hm ha.le
    (fun _ h => (kn _ h).1) msh
  have hpay : a^2 * (-b.budget - ε) ≤ b.lampPay H heat k := by
    have e := (abs_le.mp (kn θ hθ).2).1
    change -(a^2 * _) ≤ _ - H.payout (L.pleat a θ) (L.blind.pleat a θ) at e
    linarith
  rw [show a^2 = (s^2)⁻¹ by exact inv_pow _ _, inv_mul_le_iff₀ (by positivity)] at hpay
  exact hpay

omit hb hd hz in
theorem emits [ReplicaAPI]
    (hn : 0 < n) (hc : C.Quality D.ℓ)
    (hk : (H.kit heat).Valid)
    (hp : (H.kit heat).engine.Pays d)
    (light : ∀ b : Glimmer D, b.Valid → b.Lantern H heat d)
    (flash : ∀ a : Glimmer D, a.Valid → ∃ Z : a.Panels s, Z.Aligned W heat d) :
    Paid D ((H.kit heat).engine.repl d) := by
  intro _ b hb hd
  obtain ⟨Z,hz⟩ := flash b hb
  exact ⟨_, hb.lamp_shines S hd,
    (light b hb).bound hb hd hw hs hz wd hn hc hk hp⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
