/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Between
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.NSA.Opack
public import OAI.NumberTheory.RankCircuits.NSA.Select

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

/-!
# Extrema

Residue-valued legal families on nonempty testable domains attain
maxima. The selection works in legal families.
-/

theorem Scale.exists_tiny (G : Scale) : ∃ ε, 0 < ε ∧ G.Tiny ε := by
  let v := G.v
  have p : 1 < v := lt_of_lt_of_le (by norm_num) G.two_le
  refine ⟨(v ^ (idx+1))⁻¹, ?_, tiny_iff.mpr fun n => ?_⟩
  · change 0 < (G.v ^ _)⁻¹
    standardize with p
    positivity
  · change |(G.v ^ _)⁻¹| < _
    have h := idx_large n
    standardize with p h
    rw [abs_of_pos (by positivity)]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ p (by omega))



/- Near maximizers of bounded above internal functions -/

variable {I : Obj.{u}}

theorem nearMax_exists [e : Nonempty I] (f : I ⟶ᵢ ℝˢ) {ε : ℝˢ} (p : 0 < ε)
    (hb : ∃ b, ∀ x, f x ≤ b) :
    ∃ y, ∀ x, f x ≤ f y + ε := by
  standardize with e p hb
  have h : BddAbove (Set.range f) := by
    obtain ⟨b,h⟩ := hb
    exact ⟨b,by rintro _ ⟨x,rfl⟩; exact h _⟩
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f) (sub_lt_self _ p)
  exact ⟨y,fun x => (le_csSup h ⟨x,rfl⟩).trans (sub_lt_iff_lt_add.mp hy).le⟩



variable {G : Scale}

theorem mod_bdd {f : I → ℝˢ} (h : ∀ x, G.Mod (f x)) :
    ∃ b, ∀ x, f x ≤ b := by
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  exact ⟨ε⁻¹,fun x => by trop only [p,t,h x]⟩

theorem Legal.exists_mod_bound {f : I → ℝˢ} (hf : Legal f)
    (h : ∀ x, G.Mod (f x)) :
    ∃ b, G.Mod b ∧ 0 ≤ b ∧ ∀ x, |f x| ≤ b := by
  have p : 1 ≤ G.v := by trop
  suffices t : ∃ n : ℕ, ∀ x, |f x| ≤ G.v ^ n by
    obtain ⟨n,k⟩ := t
    exact ⟨_,(show G.Mod G.v by trop).pow n,pow_nonneg (zero_le_one.trans p) _,k⟩
  by_contra! ht
  obtain ⟨x,k⟩ := saturation (fun n x => G.v ^ n < |f x|) (by intro; legal)
    (fun n => by obtain ⟨x,e⟩ := ht n; exact ⟨x,fun _ l => lt_of_le_of_lt (pow_le_pow_right₀ p l) e⟩)
  obtain ⟨n,e⟩ := Scale.mod_iff.mp (h x)
  exact (k n).not_ge e

theorem Legal.exists_tiny_bound [Testable I] {f : I → ℝˢ} (hf : Legal f)
    (h : ∀ x, G.Tiny (f x)) :
    ∃ b, G.Tiny b ∧ 0 < b ∧ ∀ x, |f x| ≤ b := by
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  by_cases e : Nonempty I
  · let g := ipack fun x => |f x|
    have eg (x) : g x = |f x| := ipack_apply (by legal) x
    have m x : G.Tiny (g x) := eg x ▸ (h x).abs
    obtain ⟨y,hy⟩ := nearMax_exists g p (mod_bdd (fun x => (m x).mod))
    refine ⟨g y + ε, (m y).add t, by rw [eg]; positivity, fun x => ?_⟩
    rw [← eg]; exact hy _
  · exact ⟨ε,t,p,fun x => (e ⟨x⟩).elim⟩

theorem Legal.exists_max [Testable I] [Nonempty I] {f : I → G.R} (hf : Legal f) :
    ∃ y, ∀ x, f x ≤ f y := by
  obtain ⟨f,h,rfl⟩ := hf.liftRes
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  obtain ⟨y,hy⟩ := nearMax_exists f p (mod_bdd h)
  exact ⟨y,fun x => by rtrop only [hy x,t,h x,h y]⟩

theorem Legal.exists_min [Testable I] [Nonempty I] {f : I → G.R} (hf : Legal f) :
    ∃ y, ∀ x, f y ≤ f x := by
  simpa using Legal.exists_max (f:=fun x => -f x) (by legal)



variable {J : I → Obj.{v}} {f : ∀ i, J i → G.R}

@[internal] def curryISigma {B : I ⟶ᵢ fixed (Type v)} {C : Obj.{w}}
    (g : ISigma B ⟶ᵢ C) (i : I) : B i ⟶ᵢ C :=
  ★(fun y => g ⟨i,y⟩)

variable [Testable I] [∀ i, Testable (J i)]

theorem Legal.approxRes2 (hf : Legal f) (hJ : Legal J) :
    ∃ g : ∀ i, J i ⟶ᵢ ℝˢ, Legal g ∧ ∀ i j, g i j =ₐ[G.v] (f i j).val := by
  obtain ⟨J,rfl⟩ := hJ.internal
  have l : Legal (fun p : ISigma J => f (ISigma.fst p) (ISigma.snd p)) := by legal
  obtain ⟨g,hg⟩ := l.approxRes
  refine ⟨curryISigma g, by legal, fun i j => ?_⟩
  have e : curryISigma g i j = g (ISigma.mk i j) := by standardize; rfl
  rw [e]
  simpa only [ISigma.apply_mk] using hg (ISigma.mk i j)


theorem Legal.liftRes2 (hf : Legal f) (hJ : Legal J) :
    ∃ g : ∀ i, J i ⟶ᵢ ℝˢ, Legal g ∧ (∀ i j, G.Mod (g i j)) ∧
      f = fun i j => G.res (g i j) := by
  obtain ⟨g,lg,h⟩ := hf.approxRes2 hJ
  exact ⟨g,lg,fun i j => by rtrop only [h i j],
    funext fun i => funext fun j => (Scale.res_eq (h i j)).symm⟩

@[internal] def pickNear {K : Obj} (g : K ⟶ᵢ ℝˢ) (ε : ℝˢ)
    (h : ∃ y, ∀ x, g x ≤ g y + ε) : K := ★(h.choose)

theorem pickNear_spec {K : Obj} (g : K ⟶ᵢ ℝˢ) (ε : ℝˢ)
    (h : ∃ y, ∀ x, g x ≤ g y + ε) (x : K) :
    g x ≤ g (pickNear g ε h) + ε := by standardize; exact h.choose_spec x

theorem Legal.choose_max [∀ i, Nonempty (J i)] (hf : Legal f) (hJ : Legal J) :
    ∃ y : ∀ i, J i, Legal y ∧ ∀ i x, f i x ≤ f i (y i) := by
  obtain ⟨g,lg,h,rfl⟩ := hf.liftRes2 hJ
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  have e i := nearMax_exists (g i) p (mod_bdd (h i))
  let y i := pickNear (g i) ε (e i)
  refine ⟨y,by legal, fun i x => ?_⟩

  have a : g i x ≤ g i (y i) + ε := pickNear_spec ..
  rtrop only [a,t,h i x, h i (y i)]

theorem Legal.choose_min [∀ i, Nonempty (J i)] (hf : Legal f) (hJ : Legal J) :
    ∃ y : ∀ i, J i, Legal y ∧ ∀ i x, f i (y i) ≤ f i x := by
  simpa using Legal.choose_max (f:=fun i j => -f i j) (by legal) hJ

end OAI.NumberTheory.RankCircuits.NSA
