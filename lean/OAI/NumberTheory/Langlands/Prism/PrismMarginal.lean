module

public import OAI.NumberTheory.Langlands.ProductRoom
import OAI.NumberTheory.Langlands.PrismGeo

/-!
# Specialized marginals matching on shared rays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism


open MeasureTheory

variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] {o : Y}
  {L : Type*} [CompleteLattice L] [Ranked L]
  {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]

/-- A coordinate whose multiples specialize along a fixed path. -/
def Direct (Q : Prism L o) (G : Grid Ω L)
    (f : Ω → ℝ) (p : ℝ → Y) : Prop :=
  ∃ S, G.Realizes S f ∧ ∀ t, 0 < t → Q.Sends (S.scale t) (p t)

variable {Q : Prism L o} {G : Grid Ω L}

lemma Direct.meas {f p} (h : Q.Direct G f p) : Measurable f :=
  h.choose_spec.1.meas

lemma Direct.mono {f p} (h : Q.Direct G f p) : Monotone f :=
  h.choose_spec.1.mono

variable [RankCC Y] [CutOK L]

namespace Carries
variable (h : Q.Carries G)


include h

omit [RankCC Y] [CutOK L] in
lemma union (w : PosReal) {s t} (hs : UpperEvent s) (ht : UpperEvent t) :
    Q.rect w (G.cut (s ∪ t)) = Q.rect w (G.cut s) ⊔ Q.rect w (G.cut t) := by
  rw [G.cut_union hs ht]
  refine (eq_of_le_of_rk_ge
    (sup_le (Q.rect_mono w le_sup_left) (Q.rect_mono w le_sup_right)) ?_).symm
  rw [← add_le_add_iff_right (rk (Q.rect w (G.cut s) ⊓ Q.rect w (G.cut t)))]
  rw [Ranked.rk_sup_add_rk_inf, ← h.inter w hs ht, G.cut_inter hs ht]
  simp only [rk_rect, Ranked.rk_sup_add_rk_inf, le_refl]

def grid (w : PosReal) : Grid Ω (BTWin o w) where
  law := G.law
  finiteLaw := inferInstance
  cut s := Q.rect w (G.cut s)
  cut_union := h.union w
  cut_inter := h.inter w
  cut_univ := by
    rw [G.cut_univ]
    apply eq_of_le_of_rk_ge le_top
    rw [rk_rect, ← Q.mass]
    exact ((BTWin.system o).rk_top w).le
  rk_cut hs := by rw [rk_rect, G.rk_cut hs]
  cut_invalid hs := by
    rw [G.cut_invalid hs]
    exact (eq_of_le_of_rk_ge bot_le (by rw [rk_rect, rk_bot, rk_bot])).symm
end Carries

variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]
  {Θ : Type*} [Preorder Θ] [MeasurableSpace Θ]
  {R : Prism M o} {H : Grid Θ M}

lemma Direct.rect_ge {f g p} (hf : Q.Direct G f p) (hg : R.Direct H g p)
    (w : PosReal) (u : ℝ) :
    Q.rect w (G.cut {x | u ≤ f x}) = R.rect w (H.cut {x | u ≤ g x}) := by
  obtain ⟨F,hf,s⟩ := hf
  obtain ⟨K,hg,t⟩ := hg
  rw [hf.cut_ge, hg.cut_ge]
  exact Q.rect_eq_of_ray R (fun c hc => ⟨_, s c hc, t c hc⟩) w u

variable (c : Q.Carries G) (d : R.Carries H)
include c d

/-- If a countable family of coordinates determining the order has
matching positive rays, then the specialized grids agree. -/
lemma Carries.match_coord {α : Type*} [PartialOrder α] [MeasurableSpace α]
    [StandardBorelSpace α] {ι : Type*} [Countable ι]
    (T : ι → α → ℝ) (hT : ∀ i, Measurable (T i)) (mT : ∀ i, Monotone (T i))
    (sep : ∀ x y, (∀ i, T i x ≤ T i y) → x ≤ y)
    {f : Ω → α} {g : Θ → α} (hf : Measurable f) (mf : Monotone f)
    (hg : Measurable g) (mg : Monotone g)
    (share : ∀ i, ∃ p, Q.Direct G (T i ∘ f) p ∧ R.Direct H (T i ∘ g) p)
    (w : PosReal) :
    (c.grid w).map f hf mf = (d.grid w).map g hg mg := by
  have e (i : ι × ℚ) : UpperEvent {x | (i.2:ℝ) ≤ T i.1 x} :=
    ⟨measurableSet_le measurable_const (hT _), fun _ _ h hx => le_trans hx (mT _ h)⟩
  refine Grid.ext_tests _ e ?_ ?_
  · intro x y h
    apply sep
    intro i
    by_contra! l
    obtain ⟨q,qy,qx⟩ := exists_rat_btwn l
    exact qy.not_ge (h (i,q) qx.le)
  · intro i
    obtain ⟨p, hf', hg'⟩ := share i.1
    rw [Grid.cut_map _ _ _ _ (e i), Grid.cut_map _ _ _ _ (e i)]
    exact hf'.rect_ge hg' w _

variable {f : Ω → ℝ} {g : Θ → ℝ} {p : ℝ → Y}
  (hf : Q.Direct G f p) (hg : R.Direct H g p)
include hf hg

namespace Carries

lemma single (w : PosReal) :
    (c.grid w).map f hf.meas hf.mono = (d.grid w).map g hg.meas hg.mono :=
  c.match_coord d (fun _ : Unit => id) (fun _ => measurable_id) (fun _ => monotone_id)
    (fun _ _ h => h ()) _ _ _ _ (fun _ => ⟨_, hf, hg⟩) w

lemma law : G.law.map f = H.law.map g :=
  congrArg Grid.law (c.single d hf hg ⟨1,zero_lt_one⟩)

lemma rect (w : PosReal) {s} (hs : UpperEvent s) :
    Q.rect w (G.cut (f ⁻¹' s)) = R.rect w (H.cut (g ⁻¹' s)) := by
  change (c.grid w).cut _ = (d.grid w).cut _
  rw [← Grid.cut_map _ _ hf.meas hf.mono hs, ← Grid.cut_map _ _ hg.meas hg.mono hs,
    c.single d hf hg w]

namespace Discrete

def Scalar := ℝ

instance : MeasurableSpace Scalar := inferInstanceAs (MeasurableSpace ℝ)
instance : StandardBorelSpace Scalar := inferInstanceAs (StandardBorelSpace ℝ)

instance : PartialOrder Scalar where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

def of (x : ℝ) : Scalar := x
def unbox (x : Scalar) : ℝ := x

end Discrete
open Discrete

/-- Matching both signed rays reads *all* measurable rectangles there. -/
lemma rect_signed {p' : ℝ → Y}
    (hf' : Q.Direct G (fun t => -f t) p') (hg' : R.Direct H (fun t => -g t) p')
    (w : PosReal) {s} (hs : MeasurableSet s) :
    Q.rect w (G.cut (f ⁻¹' s)) = R.rect w (H.cut (g ⁻¹' s)) := by
  have af : Measurable (of ∘ f) := hf.meas
  have bf : Monotone (of ∘ f) :=
    fun _ _ h => (hf.mono h).antisymm (neg_le_neg_iff.mp (hf'.mono h))
  have ag : Measurable (of ∘ g) := hg.meas
  have bg : Monotone (of ∘ g) :=
    fun _ _ h => (hg.mono h).antisymm (neg_le_neg_iff.mp (hg'.mono h))
  have e : UpperEvent (unbox ⁻¹' s) := ⟨hs, by
    intro a b h
    rw [show a=b from h]
    exact id⟩
  change (c.grid w).cut ((of ∘ f) ⁻¹' (unbox ⁻¹' s)) = (d.grid w).cut ((of ∘ g) ⁻¹' (unbox ⁻¹' s))
  rw [← Grid.cut_map _ _ af bf e, ← Grid.cut_map _ _ ag bg e]
  congr 1
  let T (b : Bool) := cond b unbox (fun t => -unbox t)
  have meas : Measurable unbox := @measurable_id ℝ _
  refine c.match_coord d T ?_ ?_ ?_ _ _ _ _ ?_ w
  · rintro (_|_)
    exact meas.neg
    exact meas
  · intro i a b h
    rw [show a=b from h]
  · exact fun _ _ h => (h true).antisymm (neg_le_neg_iff.mp (h false))
  · rintro (_|_)
    exact ⟨_, hf', hg'⟩
    exact ⟨_, hf, hg⟩

end Carries

variable {X Z : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X]
  [Lattice Z] [Ranked Z] [BT Z] [RankCC Z]
  (P : BT.Product X Y Z) {x : X} {z : Z} (hz : P.mul x o = z)
  (he : P.Even x Q) (he' : P.Even x R) {w : PosReal}

omit d hg in
lemma Direct.reads {S : Score M}
    (hs : ∀ t, 0 < t → R.Sends (S.scale t) (p t))
    {u : ℝ → BTWin x w} {v}
    (h : (P.room hz he' (R.carries_linear S.grid) w).Reads u v) :
    (P.room hz he c w).Reads (fun t => u (f t)) v := by
  have hg : R.Direct S.grid id p := ⟨_, S.realizes, hs⟩
  have d := R.carries_linear S.grid
  refine h.expand_events ⟨hf.meas, (c.law d hf hg).trans Measure.map_id⟩ hf.mono ?_
  intro a s hs
  exact congrArg (fun b => P.wall hz a ⊓ P.screen hz b) (c.rect d hf hg w hs)

lemma Carries.room_signed {p' : ℝ → Y}
    (hf' : Q.Direct G (fun t => -f t) p') (hg' : R.Direct H (fun t => -g t) p')
    (a : BTWin x w) {s} (hs : MeasurableSet s) :
    (P.room hz he c w).rect a (f ⁻¹' s) = (P.room hz he' d w).rect a (g ⁻¹' s) :=
  congrArg (fun b => P.wall hz a ⊓ P.screen hz b) (c.rect_signed d hf hg hf' hg' w hs)

end OAI.NumberTheory.Langlands.Prism
