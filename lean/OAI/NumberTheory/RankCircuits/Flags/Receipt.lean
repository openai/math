/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.ShowPair
public import OAI.NumberTheory.RankCircuits.Flags.AE
public import OAI.NumberTheory.RankCircuits.Flags.Arena

/-!
# Joint law on points

Pass any fine frame to a coarse joint law via an internal measure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj Tally HMeasure Filter
variable (V : C.Chart g) {X Y : V.carrier.Flag} (F : V.carrier.Frame)

structure Receipt where
  μ : HMeasure F.index
  [finite : g.ModMass μ]
  total {f : F.index → ℝˢ} (l : Legal f) (m : ∀ i, g.Mod (f i)) :
    V.read (Scale.sum (fun i => G.res (f i) * F.mass i)) = reval μ (fun i => g.res (f i))

attribute [instance] Receipt.finite

private theorem weight_exists :
    ∃ w : F.index ⟶ᵢ ℝˢ, (∀ i, 0 ≤ w i) ∧
      ∀ i, w i =ₐ[G.v] (V.rel (F.mass i)).val := by
  obtain ⟨w,h⟩ := (show Legal (fun i => V.rel (F.mass i)) by legal).approxRes
  obtain ⟨b,e⟩ := (show Legal (fun i => max (w i) 0) by legal).internal
  refine ⟨b,fun i => ?_,fun i => ?_⟩
  · rw [← congrFun e i]; exact le_max_right ..
  rw [← congrFun e i]; rtrop [h i]

private theorem mean_approx [HFinite F.index] (w : F.index ⟶ᵢ ℝˢ)
    (h : ∀ i, w i =ₐ[G.v] (V.rel (F.mass i)).val)
    {f : F.index → ℝˢ} (l : Legal f) (m : ∀ i, g.Mod (f i)) :
    hsum (fun i => w i * f i) =ₐ[G.v]
      (V.rel (Scale.sum (fun i => G.res (f i) * F.mass i))).val := by
  have e : V.rel (Scale.sum (fun i => G.res (f i) * F.mass i)) =
      Scale.sum (fun i => V.rel (F.mass i) * G.res (f i)) := by
    have lf : Legal (fun i => G.res (f i)) := Scale.legal_res_of_mod l (fun i => V.up (m i))
    unfold rel; focus_sum; intro; ring
  rw [e]
  refine Scale.sum_approx (I := F.index) (G := G)
    (g := fun i => w i * f i) (f := fun i => V.rel (F.mass i) * G.res (f i)) (by legal) ?_
  intro i
  rw [Scale.R.val_mul]
  exact (h i).mul (Scale.res_approx (V.up (m i))) (by rtrop [h i]) (V.up (m i))

instance : Nonempty (Receipt V F) := by
  obtain ⟨w,n,h⟩ := weight_exists V F
  have := G.small_hFinite F.index
  let μ := density (count (HFinset.univ F.index)) w (fun i _ => n i)
  have k {f : F.index → ℝˢ} (l : Legal f) (m : ∀ i, g.Mod (f i)) :
      heval μ f =ₐ[G.v] (V.rel (Scale.sum (fun i => G.res (f i) * F.mass i))).val := by
    have e : heval μ f = hsum (fun i => w i * f i) := by
      obtain ⟨f,rfl⟩ := l.internal
      standardize; rfl
    rw [e]; exact mean_approx V F w h l m
  have mg : g.ModMass μ := by
    have one := k (f := fun _ => 1) (by legal) (fun _ => g.mod_one)
    simp only [heval_one,Scale.res_one,one_mul,F.sum_mass] at one
    exact ⟨by rtrop only [one,V.le,V.small_dim]⟩
  refine ⟨⟨μ, ?_⟩⟩
  intro f l m
  have e := reval_approx μ l (fun i => Scale.res_approx (m i))
  unfold read
  apply Scale.res_eq
  rtrop only [k l m,V.le,e]

/-- A complete reading of a point on the atoms. -/
def Displays (p : V.Point) (f : F.index → g.R) : Prop :=
  ∃ X hx, ∃ (x : F.Code X), p = V.showFlag X hx ∧
    (∀ i, g.Mod (x.val i)) ∧ f = fun i => g.res (x.val i)

namespace Displays
variable {V F} {p q : V.Point} {f k : F.index → g.R}

theorem legal (h : V.Displays F p f) : Legal f :=
  let ⟨_,_,_,_,m,e⟩ := h
  e ▸ Scale.legal_res_of_mod (by legal) m

theorem constant (a) : V.Displays F (V.constant a) (fun _ => a) := by
  have e := V.show_const a.mod (ma := V.up a.mod)
  rw [Scale.res_val] at e
  exact ⟨_,_,F.const _ _,e.symm,fun _ => a.mod,by simp⟩

theorem add (h : V.Displays F p f) (j : V.Displays F q k) :
    V.Displays F (p + q) (fun i => f i + k i) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  exact ⟨_,_,x.add y,(V.show_add ..).symm,fun i => (m i).add (n i),
    funext (fun i => (Scale.res_add (m i) (n i)).symm)⟩

theorem inf (h : V.Displays F p f) (j : V.Displays F q k) :
    V.Displays F (p ⊓ q) (fun i => min (f i) (k i)) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  exact ⟨_,_,x.inf y,(V.show_inf ..).symm,fun i => (m i).min (n i),
    funext (fun i => (Scale.res_min (m i) (n i)).symm)⟩

theorem sup (h : V.Displays F p f) (j : V.Displays F q k) :
    V.Displays F (p ⊔ q) (fun i => max (f i) (k i)) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  exact ⟨_,_,x.sup y,(V.show_sup ..).symm,fun i => (m i).max (n i),
    funext (fun i => (Scale.res_max (m i) (n i)).symm)⟩

theorem smul (a) (h : V.Displays F p f) :
    V.Displays F (a • p) (fun i => max a 0 * f i) := by
  obtain ⟨_,hx,x,rfl,m,rfl⟩ := h
  have e := V.show_scale hx a.mod (ma := V.up a.mod)
  rw [Scale.res_val] at e
  refine ⟨_,_,x.scale _ _,e.symm,fun i => (a.mod.max g.mod_zero).mul (m i),?_⟩
  funext i
  rw [Frame.Code.val_scale, Scale.res_mul (a.mod.max g.mod_zero) (m i),
    Scale.res_max a.mod g.mod_zero,Scale.res_val,Scale.res_zero]

variable (r : Receipt V F)

theorem pairing (h : V.Displays F p f) (j : V.Displays F q k) :
    V.pairing p q = reval r.μ (fun i => f i * k i) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  have e := r.total (f := fun i => x.val i * y.val i) (by legal)
    (fun i => (m i).mul (n i))
  simp only [Scale.res_mul (x.mod _) (y.mod _),Scale.res_mul (m _) (n _)] at e
  rw [pairing_show,x.pair y]; exact e

theorem le (h : V.Displays F p f) (j : V.Displays F q k) :
    p ≤ q ↔ ∀ᶠ i in Scale.ae.{0} g r.μ, f i ≤ k i := by
  have lf : Legal f := h.legal
  have lk : Legal k := j.legal
  suffices p ≤ q ↔ reval r.μ (fun i => max (f i - k i) 0) = 0 by
    rw [this,reval_eq_zero_iff.{0} (by legal) (.of_forall (fun _ => le_max_right ..))]
    exact eventually_congr (.of_forall (fun i => by simp))
  obtain ⟨_,hx,x,rfl,m,rfl⟩ := h
  obtain ⟨_,hy,y,rfl,n,rfl⟩ := j
  have e := r.total (f := fun i => max (x.val i - y.val i) 0) (by legal)
    (fun i => ((m i).sub (n i)).max g.mod_zero)
  simp only [Scale.res_max ((x.mod _).sub (y.mod _)) G.mod_zero,
    Scale.res_max ((m _).sub (n _)) g.mod_zero,Scale.res_sub (x.mod _) (y.mod _),
    Scale.res_sub (m _) (n _),Scale.res_zero] at e
  rw [V.show_le,← V.read_eq_zero (V.small_over hx hy),x.over y,← e]
  rfl

def joint (hf : V.Displays F p f) (hk : V.Displays F q k) :
    Arena.Joint V.weight V.constant V.pairing p q where
  Rep a u := V.Displays F a (fun i => u (f i) (k i))
  Stat s u := Legal (fun i => u (f i) (k i)) ∧ s = reval r.μ (fun i => u (f i) (k i))
  AE t := ∀ᶠ i in Scale.ae.{0} g r.μ, t (f i) (k i)
  of_all h := .of_forall (fun _ => h _ _)
  mp := Eventually.mp
  rep_X := hf
  rep_Y := hk
  rep_const := constant
  rep_inf := inf
  rep_sup := sup
  rep_add := add
  rep_smul a := smul a
  rep_le := le r
  stat_pair := by
    intro _ u _ v h j
    have lh : Legal (fun i => u (f i) (k i)) := legal h
    have lj : Legal (fun i => v (f i) (k i)) := legal j
    exact ⟨by legal, pairing r h j⟩
  stat_mass := ⟨by legal,by
    rw [weight_eq]
    simpa using r.total (f := fun _ => 1) (by legal) (fun _ => g.mod_one)⟩
  stat_add := by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
    exact ⟨by legal,(reval_add _ l m).symm⟩
  stat_mul := by
    rintro c _ _ ⟨l,rfl⟩
    exact ⟨by legal,by focus_sum; intro; rfl⟩
  stat_le := by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩ h
    focus_sum +full; exact h
  strict := by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩ h e
    exact ae_eq_of_reval_ge.{0} l m h e

end Displays

theorem displays_pair (p q : V.Point) :
    ∃ F, ∃ f k, V.Displays F p f ∧ V.Displays F q k := by
  obtain ⟨X,hx,rfl⟩ := V.show_surj p
  obtain ⟨Y,hy,rfl⟩ := V.show_surj q
  obtain ⟨b,n,m,u,w⟩ := hx.both hy
  obtain ⟨_,su,l⟩ := u.trim (by trop) (V.up m.neg) (V.up m)
  obtain ⟨_,sw,r⟩ := w.trim (by trop) (V.up m.neg) (V.up m)
  obtain ⟨F,x,y,_,memX,memY,_⟩ := su.frame sw
  exact ⟨F,_,_,
    ⟨_,_,x,rfl,fun i => by trop [l _ (memX i)],rfl⟩,
    ⟨_,_,y,rfl,fun i => by trop [r _ (memY i)],rfl⟩⟩

theorem jointPoint (p q : V.Point) :
    Nonempty (Arena.Joint V.weight V.constant V.pairing p q) := by
  obtain ⟨_,_,_,h,k⟩ := V.displays_pair p q
  exact ⟨Displays.joint Classical.ofNonempty h k⟩

end OAI.NumberTheory.RankCircuits.HX.Chart
