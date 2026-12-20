/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Pole

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable {X₀ Y₀ : HPrime → H.Obj}
  {a₀ : W.Bundle X X₀} {b₀ : W.Bundle Y Y₀}
  {i : ∀ p, X₀ p ⟶ₕ X' p} {j : ∀ p, Y₀ p ⟶ₕ Y' p}
  {s : Scale}

/-- Wear through a smaller hot lattice. -/
def wear (a : W.Bundle X X') (i : ∀ p, X₀ p ⟶ₕ X' p) (U : X.Sub) (p : HPrime) : G.R :=
  (a.red p U).leak (i p).range

def fee (a : W.Bundle X X') (i : ∀ p, X₀ p ⟶ₕ X' p) (U : X.Sub) : G.R :=
  Scale.sumOn t.pays (a.wear i U)

@[legal] theorem legal_wear : Legal (@wear G _ C _ H t W) := by unfold wear; legal
@[legal] theorem legal_fee : Legal (@fee G _ C _ H t W) := by unfold fee; legal

/-- A smaller-lattice label on the same cold object, specialising via
`i`, with sharp volume change. Asymptotics through `s` (default `r`). -/
structure Shrink (a : W.Bundle X X') (a₀ : W.Bundle X X₀) (i : ∀ p, X₀ p ⟶ₕ X' p)
    (s : Scale := t.r) : Prop where
  le : @LE.le Scale _ s t.r
  legal_i : Legal i
  spec {p : HPrime} : p ∈ t.pays → a₀.Spec a p (Hom.id X) (i p)
  pole_zero : a₀.pole a (Hom.id X) =ₐ[s.v] 0
  volume : a₀.vol =ₐ[s.v] a.vol - a.fee i ⊤

theorem legal_wear_p (a : W.Bundle X X') (hx : Legal X₀) (hi : Legal i) (U : X.Sub) :
    Legal (a.wear i U) := by
  have hx' : Legal X' := a.legal_hot
  legal

theorem wear_nonneg (a : W.Bundle X X') (i : ∀ p, X₀ p ⟶ₕ X' p) (U : X.Sub) (p : HPrime) :
    0 ≤ a.wear i U p := Sub.leak_nonneg ..

theorem fee_nonneg (a : W.Bundle X X') (hx : Legal X₀) (hi : Legal i) (U : X.Sub) :
    0 ≤ a.fee i U :=
  Scale.sumOn_nonneg t.pays (a.legal_wear_p hx hi U) (fun _ _ => wear_nonneg ..)

theorem wear_top [W.Sound] (a : W.Bundle X X') (i : ∀ p, X₀ p ⟶ₕ X' p) (hp : p ∈ t.primes) :
    a.wear i ⊤ p = (X' p).dim - (i p).range.dim := by
  simp [wear, a.red_top hp]

theorem fee_vanish (a : W.Bundle X X') (hx : Legal X₀) (hi : Legal i) (U : X.Sub)
    (h : ∀ p ∈ t.pays, a.red p U ≤ (i p).range) : a.fee i U = 0 := by
  symm
  rw [← reval_zero (HMeasure.count t.pays)]
  refine Scale.sumOn_congr t.pays ?_ (a.legal_wear_p hx hi U) ?_
  · legal
  · exact fun p hp => (Sub.leak_eq_zero.mpr (h p hp)).symm

theorem fee_id (a : W.Bundle X X') (U : X.Sub) : a.fee (fun p => Hom.id (X' p)) U = 0 := by
  have h : Legal X' := a.legal_hot
  refine a.fee_vanish h ?_ U ?_
  · legal
  · intro p hp s x _
    simp [hx_mem]

theorem range_prod_eq (f : X ⟶ₕ Y) (g : Z ⟶ₕ R) :
    (f.prod g).range = f.range.prod g.range := by
  ext
  simp [hx_mem,El.exists_pair,El.ext_iff]

theorem wear_prod [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y')
    (i : ∀ p, X₀ p ⟶ₕ X' p) (j : ∀ p, Y₀ p ⟶ₕ Y' p)
    (U : X.Sub) (V : Y.Sub) (hp : p ∈ t.primes) :
    (a ×ᵥ b).wear (fun p => (i p).prod (j p)) (U.prod V) p =
      a.wear i U p + b.wear j V p := by
  simp [wear,range_prod_eq,a.red_prod b hp,Sub.leak_prod]

theorem fee_prod [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y')
    (hx : Legal X₀) (hy : Legal Y₀) (hi : Legal i) (hj : Legal j)
    (U : X.Sub) (V : Y.Sub) :
    (a ×ᵥ b).fee (fun p => (i p).prod (j p)) (U.prod V) =
      a.fee i U + b.fee j V := by
  have ha : Legal X' := a.legal_hot
  have hb : Legal Y' := b.legal_hot
  unfold fee
  rw [← Scale.sumOn_add t.pays (a.legal_wear_p hx hi U) (b.legal_wear_p hy hj V)]
  refine Scale.sumOn_congr t.pays ?_ ?_ (fun p hp => a.wear_prod b i j U V (t.only hp)) <;> legal

namespace Shrink

theorem mono (h : a.Shrink a₀ i s) {s' : Scale} (hs : s' ≤ s) :
    a.Shrink a₀ i s' :=
  ⟨hs.trans h.le, h.legal_i, h.spec, by rtrop [h.pole_zero], by rtrop [h.volume]⟩

theorem legal_wear_p (h : a.Shrink a₀ i s) (U : X.Sub) : Legal (a.wear i U) :=
  a.legal_wear_p a₀.legal_hot h.legal_i U

variable [C.Compact] [W.Graded]

theorem refl (a : W.Bundle X X') :
    a.Shrink a (fun _ => Hom.id _) where
  le := le_rfl
  legal_i := by
    have : Legal X' := a.legal_hot
    legal
  spec hp := a.spec_id (t.only hp)
  pole_zero := by rtrop [a.pole_id]
  volume := by rw [fee_id]; rtrop

theorem prod (h : a.Shrink a₀ i s) (k : b.Shrink b₀ j s) :
    (a ×ᵥ b).Shrink (a₀ ×ᵥ b₀) (fun p => (i p).prod (j p)) s := by
  have eid : (Hom.id X).prod (Hom.id Y) = Hom.id _ := by ext <;> simp
  refine ⟨h.le, ?_, fun hp => by rw [← eid]; exact (h.spec hp).prod (k.spec hp), ?_, ?_⟩
  · have hx : Legal X₀ := a₀.legal_hot
    have hy : Legal Y₀ := b₀.legal_hot
    have ha : Legal X' := a.legal_hot
    have hb : Legal Y' := b.legal_hot
    have hi : Legal i := h.legal_i
    have hj : Legal j := k.legal_i
    legal
  · rw [← eid]
    rtrop -triggers only [a₀.pole_prod a b₀ b (Hom.id X) (Hom.id Y),
      h.pole_zero, k.pole_zero, h.le, t.gaps]
  · have etop : (⊤ : X.Sub).prod (⊤ : Y.Sub) = ⊤ := by ext; simp
    rw [← etop,a.fee_prod b a₀.legal_hot b₀.legal_hot h.legal_i k.legal_i]
    rtrop only [a.vol_prod b, a₀.vol_prod b₀, h.volume, k.volume,h.le,t.gaps]

variable (h : a.Shrink a₀ i s)
include h

omit [C.Compact] in
theorem fee_le_rebate (U : X.Sub) :
    a.fee i U ≤ a₀.rebate a (Hom.id X) U ⊥ := by
  unfold fee rebate
  refine Scale.sumOn_mono t.pays (h.legal_wear_p U) (a₀.legal_refund_p a (Hom.id X) U ⊥) ?_
  intro p hp
  rw [(h.spec hp).refund_eq,Hom.id_pass,sup_bot_eq,a.red_bot (t.only hp),Hom.pass_bot]
  exact Sub.leak_anti_right _ ((i p).image_le_range _)

omit [C.Compact] in
theorem fee_top_sub (U : X.Sub) :
    a.fee i ⊤ - a.fee i U = a₀.rebate a (Hom.id X) ⊤ U := by
  unfold fee rebate
  rw [← Scale.sumOn_sub t.pays (h.legal_wear_p ⊤) (h.legal_wear_p U)]
  refine Scale.sumOn_congr t.pays ?_ (a₀.legal_refund_p a (Hom.id X) ⊤ U) ?_
  · have h₁ : Legal (a.wear i ⊤) := h.legal_wear_p ⊤
    have h₂ : Legal (a.wear i U) := h.legal_wear_p U
    legal
  · intro p hp
    rw [a.wear_top _ (t.only hp),wear,Sub.leak_eq,
      (h.spec hp).refund_eq_pass,Hom.id_pass,top_sup_eq,a.red_top (t.only hp),
      a₀.red_top (t.only hp),Hom.pass,Hom.image_top,sup_comm,Sub.dim_top]
    abel

theorem mod_degree (U : X.Sub) :
    t.r.Mod (a₀.d U) ↔ t.r.Mod (a.d U) := by
  have low := a₀.grade a (Hom.id X) ⊤ U
  have high := a₀.grade a (Hom.id X) U ⊥
  rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at low
  rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at high
  rtrop only [low, high, h.pole_zero]

theorem degree {U : X.Sub} (u : t.r.Mod (a.d U)) :
    a₀.d U =ₐ[s.v] a.d U - a.fee i U := by
  have pp : t.r.Mod (a₀.pole a (Hom.id X)) := by rtrop [h.pole_zero]
  have low := a₀.grade_rebate a (Hom.id X) ⊤ U (by simp; rtrop) u pp
  have high := a₀.grade_rebate a (Hom.id X) U ⊥ ((h.mod_degree _).mpr u)
    (by simp; rtrop) pp
  rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at low
  rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at high
  rtrop -triggers only [low,high,h.pole_zero,h.fee_top_sub U,h.fee_le_rebate U,h.volume,h.le]

end Shrink


section

variable [C.Compact] [W.Graded]

omit [C.Compact] in
theorem rebate_top (hi : Legal i) (hs : ∀ {p}, p ∈ t.pays → a₀.Spec a p (Hom.id X) (i p)) :
    a₀.rebate a (Hom.id X) ⊤ ⊥ = a.fee i ⊤ := by
  unfold rebate fee
  refine Scale.sumOn_congr t.pays (a₀.legal_refund_p a _ _ _) (a.legal_wear_p a₀.legal_hot hi ⊤) ?_
  intro p hp
  rw [(hs hp).refund_eq,wear,Hom.id_pass,sup_bot_eq,
    a.red_bot (t.only hp),Hom.pass_bot,a₀.red_top (t.only hp),Hom.image_top]

theorem Shrink.of_le (he : s ≤ t.r) (hi : Legal i)
    (hs : ∀ {p}, p ∈ t.pays → a₀.Spec a p (Hom.id X) (i p))
    (pole : a₀.pole a (Hom.id X) =ₐ[s.v] 0)
    (vol : a.vol ≤ₐ[s.v] a₀.vol + a.fee i ⊤) :
    a.Shrink a₀ i s := by
  refine ⟨he,hi,hs,pole,?_⟩
  have v := a₀.grade_rebate a (Hom.id X) ⊤ ⊥ (by simp; rtrop) (by simp; rtrop)
    (by rtrop)
  rw [Hom.id_stop, inf_bot_eq, Hom.id_pass, sup_bot_eq, d_top _ _, d_top _ _,
    d_bot _ _, d_bot _ _, rebate_top hi hs] at v
  rtrop -triggers only [v,he,pole,vol]

/-- For an identity arrow, clipping contracts volume difference. -/
theorem Arrow.volume_gap (h : a₀.Arrow a (Hom.id X) i) (k : t.Speed := t.fast) :
    a.vol k - a₀.vol k ≤ₐ[t.h.v] a.mark ⊤ - a₀.mark ⊤ := by
  obtain ⟨U,hu⟩ := a.best ⊤ k
  obtain ⟨V,hv⟩ := a₀.best ⊥ k
  have up := Graded.grade_mark h ⊤ U (by rtrop [a₀.mark_top]) hu.affordable
  have lo := Graded.grade_mark h V ⊥ hv.affordable (by rw [mark_bot]; rtrop)
  rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq] at up
  rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,mark_bot,mark_bot] at lo
  unfold vol d
  rw [hu.clip, hv.clip]
  rtrop -triggers only [up, lo, a₀.rebate_nonneg a (Hom.id X) ⊤ U,
    a₀.rebate_nonneg a (Hom.id X) V ⊥, a₀.le_clip ⊤ U k, a.le_clip ⊥ V k]

theorem Arrow.shrink (h : a₀.Arrow a (Hom.id X) i) (hi : Legal i)
    (m : a.mark ⊤ ≤ₐ[t.r.v] a₀.mark ⊤ + a.fee i ⊤) :
    a.Shrink a₀ i :=
  .of_le le_rfl hi (fun hp => h.spec (t.only hp)) (by rtrop [h.pole])
    (by rtrop [h.volume_gap])

end

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
