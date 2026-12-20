/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Line

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
open Tally Growth
variable {G : Scale}

/-- Supported in the half-open interval (a,b]. -/
def VanishesOutside (f : ℝˢ → G.R) (a b : ℝˢ) : Prop :=
  ∀ t, ¬(a < t ∧ t ≤ b) → f t = 0

structure Piece (G : Scale) where
  val : ℝˢ → G.R
  lv : Legal val
  support : ∃ b, G.Mod b ∧ VanishesOutside val (-b) b

namespace Piece
set_option synthInstance.maxSize 1024
universe u

def On (F : Piece G) (a b : ℝˢ) := VanishesOutside F.val a b

instance : CoeFun (Piece G) (fun _ => ℝˢ → G.R) := ⟨val⟩

@[ext] theorem ext {F H : Piece G} (e : ∀ t, F t = H t) : F = H := by
  cases F; cases H; congr; exact funext e

def Rep (p : (ℝˢ → G.R) × ℝˢ) (F : Piece G) : Prop :=
  p.1 = F.val ∧ G.Mod p.2 ∧ F.On (-p.2) p.2

abbrev space :=
  let t := internalSpace Dyn.{0}
  ((t.hom t.witness).prod t).witness

instance : Law (Piece G) space := Law.present Rep

variable {F H : Piece G} {a b c d : ℝˢ}

theorem On.mono (h : F.On a b) (l : c ≤ a) (u : b ≤ d) : F.On c d :=
  fun _ r => h _ fun ⟨x,y⟩ => r ⟨l.trans_lt x,y.trans u⟩

instance : AllLegal (Piece G) := by
  constructor; intro F
  obtain ⟨b,m,s⟩ := F.support
  have l := F.lv
  exact legal_present (R := Rep) (a := (F.val,b)) (by legal) ⟨rfl,m,s⟩

theorem legal_iff {I : Obj} [Testable I] (x : I → Piece G) :
    Legal x ↔ Legal (fun i => (x i).val) ∧ ∃ b, G.Mod b ∧ ∀ i, (x i).On (-b) b := by
  refine (legal_family_present_iff (fun _ => Rep) x).trans ?_
  constructor
  · rintro ⟨p,_,r⟩
    obtain ⟨b,m,_,h⟩ := Legal.exists_mod_bound (by legal)
      (fun i => (r i).2.1)
    rw [← funext fun i => (r i).1]
    exact ⟨by legal,b,m,fun i =>
      (r i).2.2.mono (by trop only [h i]) (by trop only [h i])⟩
  · rintro ⟨l,b,m,s⟩
    exact ⟨fun i => ((x i).val,b),by legal,fun _ => ⟨rfl,m,s _⟩⟩

@[legal] theorem legal_val : Legal (@val G) := by
  legal_intro I x hx
  exact plot_iff_legal.mpr ((legal_iff x).mp hx.asLegal).1

def make (f : ℝˢ → G.R) (lf : Legal f) (a b) (ma : G.Mod a) (mb : G.Mod b)
    (s : VanishesOutside f a b) : Piece G :=
  ⟨f,lf,max (-a) b,by trop,fun _ r => s _ fun h => r (by trop only [h])⟩

@[legal] theorem legal_make : Legal (@make G) := by
  legal_intro I f hf _lf _l a ha b hb ma _hma mb _hmb s _hs
  refine plot_iff_legal.mpr (legal_family_present (fun _ => Rep) _
    (fun i => (f i,max (-a i) (b i))) (by legal) ?_)
  intro i
  unfold Rep
  dsimp only
  exact ⟨rfl,by trop [ma i,mb i],fun t r => s i t fun h => r (by trop only [h])⟩

def integral (F : Piece G) : G.R :=
  let b := F.support.choose
  let mb := F.support.choose_spec.1
  reval (G.line (-b) b mb.neg mb) F

private theorem up (ma mb mc md) (s : F.On a b) (l : c ≤ a) (u : b ≤ d) :
    reval (G.line a b ma mb) F = reval (G.line c d mc md) F := by
  rw [Scale.reval_line_restrict _ _ mc md l u F.lv]
  congr 1
  funext t; split
  · rfl
  · exact (s _ (by assumption)).symm

theorem integral_eq (ma mb) (s : F.On a b) :
    F.integral = reval (G.line a b ma mb) F := by
  unfold integral
  let u := F.support.choose
  have mu : G.Mod u := F.support.choose_spec.1
  rw [up ma mb (mu.neg.min ma) (mu.max mb) s (min_le_right ..) (le_max_right ..)]
  exact up _ _ _ _ F.support.choose_spec.2 (min_le_left ..) (le_max_left ..)

@[legal] theorem legal_integral : Legal (@integral G) := by
  legal_intro I x hx
  obtain ⟨_,b,m,s⟩ := (legal_iff x).mp hx.asLegal
  rw [funext fun i => integral_eq m.neg m (s i)]
  legal

theorem common (F H : Piece G) :
    ∃ b, G.Mod b ∧ F.On (-b) b ∧ H.On (-b) b :=
  let ⟨_,f,s⟩ := F.support
  let ⟨_,h,t⟩ := H.support
  ⟨_,f.max h,On.mono s (by trop) (le_max_left ..),On.mono t (by trop) (le_max_right ..)⟩

theorem integral_le (h : ∀ t, F t ≤ H t) : F.integral ≤ H.integral := by
  obtain ⟨_,m,s,t⟩ := common F H
  rw [integral_eq m.neg m s,integral_eq m.neg m t]
  focus_sum; exact h

/-! ## Exchanging integrals -/
open HMeasure
section
variable {I : Obj.{u}}
variable (μ : HMeasure I) [G.ModMass μ] [SlimSupport μ] (x : I → Piece G) (lx : Legal x)

include lx in
omit [G.ModMass μ] in
theorem support_on_supp : ∃ b, G.Mod b ∧ ∀ i ∈ supp μ, (x i).On (-b) b := by
  have : Testable (SupportObj μ) := SlimSupport.test
  obtain ⟨_,b,n,s⟩ := (legal_iff (fun i : SupportObj μ => x (ival i))).mp (by legal)
  exact ⟨b,n,fun i hi => by simpa only [ival_isub] using s (isub i (HFinset.mem_pred.mpr hi))⟩

include lx in
theorem vanish_mix (s : ∀ i ∈ supp μ, (x i).On a b) :
    VanishesOutside (fun t => reval μ (fun i => x i t)) a b := by
  intro t r
  simpa using reval_congr μ (by legal) (by legal) (fun i hi => s i hi t r)

def mix (lx : Legal x) : Piece G where
  val t := reval μ (fun i => x i t)
  lv := by legal
  support :=
    let ⟨b,m,s⟩ := support_on_supp μ x lx
    ⟨b,m,vanish_mix μ x lx s⟩

theorem mix_on (s : ∀ i ∈ supp μ, (x i).On a b) :
    (mix μ x lx).On a b := vanish_mix μ x lx s

theorem integral_mix :
    (mix μ x lx).integral = reval μ (fun i => (x i).integral) := by
  obtain ⟨b,m,s⟩ := support_on_supp μ x lx
  rw [integral_eq m.neg m (mix_on μ x lx s)]
  exact (reval_comm _ μ (f := fun t i => x i t) (by legal)).trans
    (reval_congr _ (by legal) (by legal) (fun i hi => (integral_eq m.neg m (s i hi)).symm))

end

private theorem support2 {I : Probe} {K : I → Obj} [∀ i, Testable (K i)]
    (x : ∀ i, K i → Piece G) (lK : Legal K) (lx : Legal x) :
    ∃ b, G.Mod b ∧ ∀ i j, (x i j).On (-b) b := by
  obtain ⟨K,rfl⟩ := lK.internal
  obtain ⟨_,b,n,s⟩ := (legal_iff (fun p : ISigma K => x (ISigma.fst p) (ISigma.snd p))).mp (by legal)
  exact ⟨b,n,fun i j => by rw [← ISigma.apply_mk x i j]; exact s _⟩

@[legal] theorem legal_mix : Legal (@mix G) := by
  legal_intro I k hk μ hμ m _hm h _hh x hx lx _hl
  have : ∀ i, Testable (SupportObj (μ i)) := fun _ => SlimSupport.test
  obtain ⟨b,n,s⟩ := support2 (fun i (j : SupportObj (μ i)) => x i (ival j)) (by legal) (by legal)
  rw [plot_iff_legal,legal_iff (I := I)]
  refine ⟨?_,b,n,fun i => mix_on _ _ _ fun j hj => ?_⟩
  · simp only [mix]; legal
  · simpa only [ival_isub] using s i (isub j (HFinset.mem_pred.mpr hj))

/-! ## Linearity -/

instance : Zero (Piece G) :=
  ⟨⟨fun _ => 0, by legal,0,G.mod_zero,fun _ _ => rfl⟩⟩

theorem zero_val (t) : (0 : Piece G) t = 0 := rfl

theorem zero_on : (0 : Piece G).On a b := fun _ _ => rfl

theorem integral_zero : (0 : Piece G).integral = 0 := by
  rw [integral_eq G.mod_zero G.mod_zero zero_on]
  focus_sum; intro; rfl

instance : Add (Piece G) where
  add F H := ⟨fun t => F t + H t, by legal,
    let ⟨b,m,s,t⟩ := common F H
    ⟨b,m,fun _ r => by dsimp only; rw [s _ r,t _ r,add_zero]⟩⟩

instance : SMul G.R (Piece G) where
  smul y F := ⟨fun t => y * F t, by legal,
    let ⟨b,m,s⟩ := F.support
    ⟨b,m,fun _ r => by dsimp only; rw [s _ r,mul_zero]⟩⟩

instance : Neg (Piece G) := ⟨fun F => (-1 : G.R) • F⟩
instance : Sub (Piece G) := ⟨fun F H => F + -H⟩

def mulRight (F : Piece G) (a : G.R) := a • F
def div (F : Piece G) (a : G.R) := a⁻¹ • F

variable (F H)
theorem add_val (t) : (F+H) t = F t + H t := rfl
theorem smul_val (y : G.R) (t) : (y • F) t = y * F t := rfl
theorem neg_val (t) : (-F) t = -F t := neg_one_mul _
theorem sub_val (t) : (F-H) t = F t - H t := by
  change (F + -H) t = _
  rw [add_val,neg_val,sub_eq_add_neg]
theorem mulRight_val (y : G.R) (t) : F.mulRight y t = F t * y := mul_comm ..
theorem div_val (y : G.R) (t) : F.div y t = F t / y :=
  (div_eq_inv_mul ..).symm

variable {F H}

theorem On.add (s : F.On a b) (t : H.On a b) : (F+H).On a b :=
  fun _ r => by rw [add_val,s _ r,t _ r,add_zero]
theorem On.smul (s : F.On a b) (y : G.R) : (y • F).On a b :=
  fun _ r => by rw [smul_val,s _ r,mul_zero]
theorem On.neg (s : F.On a b) : (-F).On a b := s.smul _
theorem On.sub (s : F.On a b) (t : H.On a b) : (F-H).On a b := s.add t.neg

@[legal] theorem legal_add : Legal (fun F H : Piece G => F + H) := by
  legal_intro I x hx y hy
  obtain ⟨_,a,m,s⟩ := (legal_iff x).mp hx.asLegal
  obtain ⟨_,b,n,t⟩ := (legal_iff y).mp hy.asLegal
  rw [plot_iff_legal,legal_iff (I := I)]
  exact ⟨show Legal (fun i z => x i z + y i z) by legal,_,m.max n,
    fun i => ((s i).mono (by trop) (by trop)).add ((t i).mono (by trop) (by trop))⟩

@[legal] theorem legal_smul : Legal (fun (y : G.R) (F : Piece G) => y • F) := by
  legal_intro I y hy x hx
  obtain ⟨_,a,m,s⟩ := (legal_iff x).mp hx.asLegal
  rw [plot_iff_legal,legal_iff (I := I)]
  exact ⟨show Legal (fun i z => y i * x i z) by legal,_,m,fun i => (s i).smul _⟩

@[legal] theorem legal_neg : Legal (fun F : Piece G => -F) := by
  change Legal (fun F : Piece G => (-1 : G.R) • F)
  legal

@[legal] theorem legal_sub : Legal (fun F H : Piece G => F - H) := by
  change Legal (fun F H : Piece G => F + -H)
  legal

@[legal] theorem legal_mulRight : Legal (@mulRight G) := by unfold mulRight; legal

@[legal] theorem legal_div_const (y : G.R) : Legal (fun F : Piece G => F.div y) := by
  unfold div; legal

variable (F H)

theorem integral_add : (F+H).integral = F.integral + H.integral := by
  obtain ⟨_,m,s,t⟩ := common F H
  rw [integral_eq m.neg m (s.add t),integral_eq m.neg m s,integral_eq m.neg m t]
  focus_sum; intro; rfl

theorem integral_smul (y : G.R) : (y • F).integral = y * F.integral := by
  obtain ⟨_,m,s⟩ := F.support
  rw [integral_eq m.neg m (On.smul s y),integral_eq m.neg m s]
  focus_sum; intro; rfl

theorem integral_neg : (-F).integral = -F.integral :=
  (integral_smul F (-1)).trans (neg_one_mul _)

theorem integral_sub : (F-H).integral = F.integral - H.integral :=
  (integral_add F (-H)).trans (by rw [integral_neg,sub_eq_add_neg])

theorem integral_mulRight (y : G.R) : (F.mulRight y).integral = F.integral * y :=
  (integral_smul F y).trans (mul_comm ..)
theorem integral_div (y : G.R) : (F.div y).integral = F.integral / y :=
  (integral_smul F y⁻¹).trans (div_eq_inv_mul ..).symm

end Piece
end OAI.NumberTheory.RankCircuits.NSA

/-- Rewrite scalar expressions as layer integrals in `layer`. -/
register_simp_attr layer_integral

/-- Evaluate densities in `layer`. -/
register_simp_attr layer_val
