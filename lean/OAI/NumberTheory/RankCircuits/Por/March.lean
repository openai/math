/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Wobble
public import OAI.NumberTheory.RankCircuits.Por.Overtake
public import OAI.NumberTheory.RankCircuits.Por.Ratio

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

open Filter
open scoped Topology

namespace Stage.Cruise

variable {S : Stage F ξ ε r} {C : ℝ} (q : S.Cruise C)
  {x : ℝˢ} (l : x ≼ 1) (i : ℤ) {h w : ℝˢ}

local notation "lim" => Pas.Roll.returns (r.θ z) (-i)

lemma rect_return (W : Size w ε) (H : Size h ε) :
    Tendsto (fun j => (S.rect (r.size W j) H).fuel (Token.tap (-j) x l) / r.ratio j)
      lim (𝓝 (span ε w * (span ε h * (q.width l i H).floor))) := by
  have m := q.wobble_limit l i H (r.size W) ((r.zoom_lim W).mono_left (Pas.Roll.returns_atTop ..))
  apply ((m.const_mul (span ε h)).const_mul (span ε w)).congr
  intro j
  dsimp only
  rw [Body.fuel,rect_mass,r.distill W,eq_div_iff (r.ratio_pos _).ne']
  ring


include q in
lemma diamond_fuel (W : Size w ε) (H : Size h ε)
    {a} (ha : r.Tag ε i a)
    {d t u v} (D : Size d ε) (T : Size t ε) (U : Size u ε) (V : Size v ε)
    (width : w = u + v) (depth : h = d + t)
    (wide : a.t*r.p.log + h*a.b ≤ w)
    (wide' : a.t*r.p.log + d*a.b ≤ u) :
    (S.bar ha H).fuel (Token.tap i x l) - (S.bar ha T).fuel (Token.tap i x l) ≤
      (S.rect W H).fuel (Token.tap i x l) - (S.rect V H).fuel (Token.tap i x l)
        - (S.rect U T).fuel (Token.tap i x l) := by
  apply (((q.bar_fin l ha H).st_energy.sub (q.bar_fin l ha T).st_energy).le
    (((q.rect_fin l i W H).st_energy.sub (q.rect_fin l i V H).st_energy).sub
      (q.rect_fin l i U T).st_energy)).mpr
  have k := S.diamond_rect W H ha D T U V width depth wide wide' (Token.tap i x l)
  trop only [k]


lemma march {d u} (D : Size d ε) (U : Size u ε) {a : ℤ → Slot}
    (ha : ∀ j, r.Tag ε (-j) (a j))
    (wide : ∀ j, (a j).t*r.p.log + d*(a j).b ≤ r.zoom j u)
    (H : Size h ε) (n : ℕ) (eqn : h = d * (n + 1)) :
    AtMost lim
      (fun j => (S.bar (ha j) H).fuel (Token.tap (-j) x l) / r.ratio j)
      (span ε u * (span ε h * (q.width l i H).floor)) := by
  induction n generalizing h with
  | zero =>
    simp only [Nat.cast_zero,zero_add,mul_one] at eqn
    subst h
    refine atMost (q.rect_return l i U D) (fun j => ?_)
    obtain ⟨_,b⟩ := S.over_bar (r.size U j) D (ha j) (wide j)
    exact div_le_div_of_nonneg_right (b.fuel (q.rect_fin l (-j) _ _)) (r.ratio_pos j).le
  | succ n ih =>
    let t := d * (n + 1)
    have T : Size t ε := by
      have p : 0 < (n:ℝˢ)+1 := by positivity
      have e : (n:ℝˢ)+1 = std ((n:ℝ)+1) := by standardize; rfl
      unfold t; trop only [D,p,e]
    have dt : h = d + t := by rw [eqn]; unfold t; push_cast; ring
    obtain ⟨g,hg,L⟩ := ih T rfl
    let v := t*r.b
    have V : Size v ε := by unfold v; trop only [T,S.zone]


    have L' := ((q.rect_return l i (U.plus V) H).sub (q.rect_return l i V H)).sub
      (q.rect_return l i U T)
    have K := L'.add L
    rw [sub_add_cancel,U.span_add V,add_mul,add_sub_cancel_right] at K
    refine atMost K (fun j => ?_)
    dsimp only
    refine le_trans ?_ (add_le_add_right (hg j) _)
    rw [← sub_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right (r.ratio_pos _),
        ← sub_le_iff_le_add]
    have e : r.zoom j (u+v) = r.zoom j u + r.zoom j v := add_mul ..
    apply q.diamond_fuel l (-j) (r.size (U.plus V) j) H (ha j) D T
      (r.size U j) (r.size V j) e dt _ (wide j)
    rw [dt,e,add_mul,← add_assoc]
    apply add_le_add (wide j)
    rw [(ha j).2.1, ← mul_assoc]
    exact le_rfl


include q in
theorem escalate (W : Size w ε) (H : Size h ε) {b} (B : Size b ε)
    {a : ℤ → Slot} (ha : ∀ j, r.Tag ε (-j) (a j))
    (thick : ∀ j, (a j).t * r.p.log = r.zoom j b)
    {c : ℝ} (bound : ∀ j, c ≤ (S.bar (ha j) H).pace (Token.tap (-j) x l)) :
    c ≤ (S.rect W H).pace (Token.tap i x l) := by
  let r₀ := (q.width l i H).floor
  refine le_trans (b := r₀) ?_ ((q.width l i H).floor_le W)
  have bp := B.span_pos S.e.1
  have hp := H.span_pos S.e.1
  have hb : Size (h*r.b) ε := by trop only [H,S.zone]
  by_contra! k
  obtain ⟨n,p⟩ := exists_nat_gt (span ε (h*r.b) * r₀ / (span ε b * (c-r₀)))
  rw [div_lt_iff₀ (mul_pos bp (sub_pos.mpr k))] at p
  have np : 0 < (n:ℝˢ)+1 := by positivity
  have ne : (n:ℝˢ)+1 = std ((n:ℝ)+1) := by standardize; rfl
  let d := h / (n+1)
  have D : Size d ε := by unfold d; trop only [H,np,ne]
  have U : Size (d*r.b) ε := by trop only [D,S.zone]
  obtain ⟨g,hg,L⟩ := q.march l i D (B.plus U) ha (by
    intro j
    rw [thick,(ha j).2.1]
    unfold Grove.zoom; exact le_of_eq (by ring)) H n (div_mul_cancel₀ _ np.ne').symm


  have k' : span ε b * (span ε h * c) ≤
      span ε (b + d*r.b) * (span ε h * r₀) := by
    refine ge_of_tendsto L (.of_forall fun j => le_trans ?_ (hg j))
    dsimp only
    rw [le_div_iff₀ (r.ratio_pos _),Body.fuel,S.bar_mass,thick,r.distill B]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (bound j)
      (mul_nonneg (mul_nonneg bp.le (r.ratio_pos _).le) hp.le))
  rw [mul_left_comm _ (span ε h),mul_left_comm _ (span ε h),mul_le_mul_iff_right₀ hp,
      B.span_add U] at k'
  have e : span ε (d*r.b) * (n+1) = span ε (h*r.b) := by
    have s := U.span.mul (show HasSt ((n:ℝˢ)+1) ((n:ℝ)+1) by rw [ne]; trop)
    have eq : d*r.b/ε*((n:ℝˢ)+1) = h*r.b/ε := by
      rw [show d*r.b/ε = h*r.b/ε/((n:ℝˢ)+1) by unfold d; ring,
          div_mul_cancel₀ _ np.ne']
    rw [eq] at s
    exact s.unique hb.span
  rw [← e] at p
  linarith only [p,mul_le_mul_of_nonneg_right k' (show 0 ≤ (n:ℝ)+1 by positivity),
    mul_pos bp (sub_pos.mpr k)]
