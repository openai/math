module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unary peeling economics

To promote a coupon it suffices to peel one uniform affordable fee into
steps. Even a non-affordable fee can be promoted this way: add a
step, borrowing its coupon as a horizontal detector, making the total
operation affordable.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Filter Supply
open scoped Ac

namespace Bud
open Holders
open scoped Topology

variable {I σ H : Type} [AddCommGroup H] {M : Machine I}
variable {s : Station I} {p : Lamps M} {O : Orchard σ} {q : Annual s p O H}
variable {h : Holders p} {F : O.Fee → h.Panel}
variable {w x y : Qty} {a b c : O.Fee} {Y : I → Tokens} {t : ℝ}

structure Sun (q : Annual s p O H) (h : Holders p) (F : O.Fee → h.Panel) : Prop where
  warm : h.Warm q F
  good : ∀ᶠ i in s.U.f, (p i).Good
  mild : Mild s
  mix : O.native.Mixable
  promotes : q.Promotes

theorem stepwhite (hw : s.F.White w) : StepWidth s w := ⟨hw.supports,hw.nonneg⟩

def inkAdd (q : Annual s p O H) : Qty →+ σ → ℝ where
  toFun := q.ink
  map_zero' := by simp [Annual.ink]; exact map_zero _
  map_add' := by
    intros
    simp [Annual.ink,← map_add]

theorem scale_white {r : ℚ} (hw : s.F.White w) (hr : 0 < r) : s.F.White (r • w) where
  supports i hi := by simp [hw.supports i hi]
  nonneg i := mul_nonneg hr.le (hw.nonneg i)
  positive i hi := by
    obtain ⟨k,hk⟩ := hw.positive i hi
    exact ⟨k,mul_pos hr hk⟩

theorem ink_scale (q : Annual s p O H) (w) (r : ℚ) :
    q.ink (r • w) = (r : ℝ) • q.ink w :=
  (map_rat_smul (inkAdd q) r w).trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm

/-- Inserting into a post has no obstructions. -/
def Extends (q : Annual s p O H) (Y : I → Tokens) :=
  ∀ A m, q.Post 0 A m → Fits s A m Y → q.Post 0 (fun i => A i ∪ Y i) m

namespace Sun
variable (u : Sun q h F)
include u

theorem ready : q.Ready := ⟨u.warm.valid,u.warm.sound,u.good⟩

theorem step (hw : s.F.White w) (k : Steps s w Y) : Extends q Y := by
  intro A m z f
  obtain ⟨x,o⟩ := z.mark
  exact u.warm.post (o.step f k hw.supports (u.mild.union _ _ o.trim k.trim))

/-- Adding b via a single paid button. -/
theorem raises (e : Extends q Y) {g : Button M Y} (i : q.Earns g 0 b) (d : q.Detects g 0 b)
    (hb : O.Valid b) (ha : O.Valid a) (hc : O.Valid c) :
    h.RaisesOne s x y (F a) (F c) (F (a+b)) (F (c+b)) Y := by
  refine ⟨_,mover g,i.rank,fun A m o f => delivers_iff.mp ?_,fun A m o f => ?_⟩
  · exact u.warm.delivers i (u.warm.post o) (e _ _ (u.warm.post o) f)
      ⟨f,.of_forall fun _ => rfl⟩ ha (ha.add hb)
  · exact u.warm.listens i.rank d (u.warm.post o) (e _ _ (u.warm.post o) f)
      ⟨f,.of_forall fun _ => rfl⟩ hc (hc.add hb)

theorem of_affordable
    (l : ∀ w a, s.F.White w → O.Live (q.ink w) a →
      ∀ x y, s.F.White x → s.F.White y → h.Weeds s x y (F a) (F a))
    (ha : O.Valid a) : h.Green s (F a) := by
  refine ⟨u.warm.sal ha,fun _ _ => u.warm.dense ha _,fun x y hx hy => ?_⟩
  have wx := (u.warm.whole.extensive _ hx).wide
  have t : Tendsto (fun q : ℚ => (q : ℝ)) atTop atTop := tendsto_atTop.2 fun z =>
    let ⟨_,e⟩ := exists_rat_gt z
    (eventually_ge_atTop _).mono fun _ h => e.le.trans (Rat.cast_le.mpr h)
  obtain ⟨r,hr,b,hb,hc⟩ := ((eventually_gt_atTop (0 : ℚ)).and
    (t.eventually (u.ready.sound.carry_live wx ha wx))).exists
  have hw := scale_white hx hr
  rw [← ink_scale] at hb hc
  rw [show q.ink x + q.ink (r • x) = q.ink (x + r • x) from (map_add (inkAdd q) ..).symm] at hc
  have t := u.warm.sal hc.valid
  refine .of_raise (stepwhite hw) t t ?_
    (l _ _ (white_plus hx (stepwhite hw)) hc _ _ (white_plus hx (stepwhite hw))
      (white_plus hy (stepwhite hw)))
  intro Y k
  obtain ⟨g,i⟩ := u.promotes _ hw _ k _ hb
  exact u.raises (u.step hw k) i.earns i.detects hb.valid ha ha

theorem gross_bound (x) : ∃ C : ℝ, 0 < C ∧
    ∀ A m, OrdMark s x A m → q.rate * O.gross (q.z 0 A) ≤ C := by
  let S := Set.Icc (s.here x) (fun i => s.here x i + s.pad)
  have k : IsCompact S := isCompact_Icc
  obtain ⟨c,hc⟩ := k.bddAbove_image (f := fun y => q.rate * O.gross (q.shape (y,0)))
    ((u.ready.sound.gross_continuous.comp u.warm.whole.continuous).const_mul _).continuousOn
  exact ⟨max c 1, lt_of_lt_of_le one_pos (le_max_right ..),fun A m o =>
    le_trans (hc ⟨_,PIT.Station.variety_near o.width,rfl⟩) (le_max_left ..)⟩

theorem tiny (x) {δ} (d : 0 < δ) :
    ∃ t, 0 < t ∧ ∀ a b, O.Valid a → O.Valid b → a ≤ addC b t →
      h.UpTo s x (F b) (F a) δ := by
  obtain ⟨C,c,l⟩ := u.gross_bound x
  obtain ⟨t,ht,td⟩ := exists_between (div_pos d c)
  refine ⟨t,ht,fun a b ha hb le A m o => ?_⟩
  have hb' := hb.shift u.ready.sound ht.le
  have h₁ := (u.warm.frame _ hb A).price (u.warm.frame _ hb' A) u.ready.rate m
  have h₂ := Tendsto.const_mul q.rate (u.warm.whole.even (u.warm.post o) b hb t ht)
  have g := (h₂.congr' h₁).add (u.warm.anti (u.warm.post o) ha hb' le)
  have e : q.rate * (t * O.gross (q.z 0 A)) + 0 < δ := by
    rw [add_zero,mul_left_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (l A m o) ht.le)
      ((lt_div_iff₀ c).mp td)
  filter_upwards [(h.cash s m).pos,g.eventually (ge_mem_nhds e)] with i p k
  rw [← add_div] at k
  exact le_trans (div_le_div_of_nonneg_right (gap_triangle ..) p.le) k

theorem close (ha : O.Valid a) {β : ℚ} (b : 0 ≤ β) (l : β < 1) (x) {δ} (d : 0 < δ) :
    ∃ n : ℕ, h.UpTo s x (F (((1-β^n : ℚ) : ℝ) • a)) (F a) δ := by
  obtain ⟨t,ht,k⟩ := u.tiny x d
  obtain ⟨C,_,hc⟩ := u.ready.sound.bounded ha.mem
  have t₁ : Tendsto (fun n : ℕ => (β : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by exact_mod_cast b) (by exact_mod_cast l)
  have t₂ := t₁.mul_const C
  rw [zero_mul] at t₂
  obtain ⟨n,hn⟩ := (t₂.eventually (ge_mem_nhds ht)).exists
  refine ⟨n,k _ _ ha (ha.smul (Rat.cast_nonneg.mpr
    (sub_nonneg.mpr (pow_le_one₀ b l.le)))) fun i => ?_⟩
  change a i ≤ ((1-β^n : ℚ) : ℝ) * a i + t
  rw [Rat.cast_sub,Rat.cast_one,Rat.cast_pow,sub_mul,one_mul,sub_add,le_sub_self_iff,
    sub_nonpos]
  exact le_trans (mul_le_mul_of_nonneg_left (hc i)
    (pow_nonneg (Rat.cast_nonneg.mpr b) n)) hn
end Sun

/-- One peel criterion. -/
def Cusp (q : Annual s p O H) (h : Holders p) (F : O.Fee → h.Panel) (n : ℕ) :=
  ∀ w x y a b, s.F.White w → O.Live (q.ink w) a → O.Valid b →
    let l := (n+1) • a
    h.Peeling s x y (F l) (F (b+a)) (F l) (F (b+a))
      (F (n • a)) (F b) w 1 n

theorem Sun.green (u : Sun q h F) {n} (g : Cusp q h F n) (a) (ha : O.Valid a) :
    h.Green s (F a) := by
  apply u.of_affordable _ ha
  clear a ha
  intro w a hw ha x y hx hy
  let β : ℚ := n/(n+1)
  have p : (0 : ℚ) < n+1 := add_pos_of_nonneg_of_pos n.cast_nonneg one_pos
  have b : 0 ≤ β := div_nonneg n.cast_nonneg p.le
  have l : β < 1 := (div_lt_one p).mpr (lt_add_one _)
  suffices z : h.Sprout s (fun r => F ((r : ℝ) • a)) β by
    simpa using z.weeds hx hy
  refine ⟨b,l,fun _ g _ => u.warm.sal (ha.valid.smul (Rat.cast_nonneg.mpr g)), ?_,?_,?_⟩
  · rw [Rat.cast_zero,zero_smul]
    exact fun _ _ _ _ o => u.warm.top (u.warm.post o)
  · rw [Rat.cast_one,one_smul]
    exact fun _ _ _ d => u.close ha.valid b l _ d
  intro r c rp _ _ cl x y _ _
  let d := r/(n+1)
  have dp := div_pos rp p
  have hw' := scale_white hw dp
  refine ⟨1,n,d • w,stepwhite hw',?_⟩
  have k : O.Live (q.ink (d • w)) ((d : ℝ) • a) := by
    rw [ink_scale]
    exact ha.smul u.ready.sound (Rat.cast_pos.mpr dp)
  have t := g _ x y _ _ hw' k (ha.valid.smul (Rat.cast_nonneg.mpr (sub_nonneg.mpr cl)))
  dsimp only at t
  have e : ((n+1:ℕ):ℚ)*d=r := by
    rw [Nat.cast_add,Nat.cast_one]
    exact mul_div_cancel₀ _ p.ne'
  have e' : (n : ℚ)*d=r*β := by
    dsimp only [β,d]
    rw [← mul_div_assoc,mul_comm _ r,mul_div_assoc]
  have e'' : r * β - c + d = r-c := by
    rw [← e',sub_add_eq_add_sub,← add_one_mul]; rw [Nat.cast_add,Nat.cast_one] at e; rw [e]
  have step (k : ℕ) : k • ((d : ℝ) • a) = (((k:ℚ)*d:ℚ):ℝ) • a := by
    rw [Rat.cast_mul,Rat.cast_natCast,mul_smul,Nat.cast_smul_eq_nsmul]
  rwa [step,e,step,e',← add_smul,← Rat.cast_add,e''] at t

end Bud
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
