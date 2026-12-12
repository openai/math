module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Ainf

/-!
# Reduction rings, finite Fontaine maps and compatibility

* Further interface `Red`; `PadicFinish.mod` for p-power modulus.
* `Ainf.θmod` and `Ainf.θ₀`; finite kernel descriptions.

-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

variable {p a b c m n : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

namespace Red

lemma ext {f g : Red a R →+* S}
    (h : ∀ x, f (of a R x) = g (of a R x)) (y) : f y = g y := by
  obtain ⟨x,rfl⟩ := surj a R y
  exact h x

lemma kill_multiple (h : a ∣ b) : (b : Red a R) = 0 := by
  have := Nat.cast_dvd_cast (α:=Red a R) h
  rwa [kill,zero_dvd_iff] at this

def lower (h : a ∣ b) : Red b R →+* Red a R :=
  lift (of a R) (kill_multiple h)

lemma lower_of (h : a ∣ b) (x : R) : lower h (of b R x) = of a R x :=
  lift_of _ _ _

lemma lower_surj (h : a ∣ b) :
    Function.Surjective (lower h (R:=R)) := by
  intro y
  obtain ⟨x,rfl⟩ := surj _ _ y
  exact ⟨_,lower_of h x⟩

lemma lower_self (x : Red a R) : lower dvd_rfl x = x :=
  ext (g := RingHom.id _) (lower_of dvd_rfl) x

lemma lower_lower (h : a ∣ b) (k : b ∣ c) (x : Red c R) :
    lower h (lower k x) = lower (h.trans k) x := by
  obtain ⟨x,rfl⟩ := surj _ _ x
  rw [lower_of,lower_of,lower_of]

lemma lower_map (h : a ∣ b) (f : R →+* S) (x) :
    lower h (map b f x) = map a f (lower h x) := by
  obtain ⟨x,rfl⟩ := surj _ _ x
  rw [map_of,lower_of,lower_of,map_of]

lemma ker_lower (h : a ∣ b) (x : Red b R) :
    lower h x = 0 ↔ (a : Red b R) ∣ x := by
  constructor
  · obtain ⟨x,rfl⟩ := surj _ _ x
    rw [lower_of,zero,← map_natCast (of b R)]
    exact map_dvd _
  · intro hx
    have := map_dvd (lower h) hx
    rwa [map_natCast,kill,zero_dvd_iff] at this

lemma map_surj (a) (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (map a f) := by
  intro y
  obtain ⟨y,rfl⟩ := surj _ _ y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨_, map_of a f x⟩

lemma of_inj (h : (a : R) = 0) : Function.Injective (of a R) := by
  intro x y e
  rwa [eql,h,zero_dvd_iff,sub_eq_zero] at e

section
variable (p n) (R : Type*) [CommRing R]

lemma kill_pow : (p : Red (p^n) R)^n = 0 := by
  rw [← Nat.cast_pow,kill]

lemma whole : Whole (p : Red (p^n) R) :=
  Whole.of_nilpotent ⟨n, kill_pow ..⟩

lemma whole_one : Whole (p : Red p R) :=
  Whole.of_nilpotent ⟨1, by rw [pow_one,kill]⟩

end

lemma pow_zero_iff {x : R} : of (p^n) R x = 0 ↔ (p : R)^n ∣ x := by
  rw [zero,Nat.cast_pow]

lemma pow_eq_iff {x y : R} : of (p^n) R x = of (p^n) R y ↔ (p : R)^n ∣ x-y := by
  rw [eql,Nat.cast_pow]

end Red

namespace PadicFinish

def mod (p n : ℕ) (R : Type*) [CommRing R] : PadicFinish p R →+* Red (p^n) R :=
  lift (Red.of (p^n) R) (Red.whole p n R)

lemma mod_of (n) (x : R) : mod p n R (of p R x) = Red.of (p^n) R x :=
  lift_of _ _ _

lemma mod_surj : Function.Surjective (mod p n R) := by
  intro y
  obtain ⟨x,rfl⟩ := Red.surj _ _ y
  exact ⟨_,mod_of _ x⟩

lemma zero_of_dvd (f : PadicFinish p R →+* S) (hk : (p : S)^n = 0)
    {x} (h : (p : PadicFinish p R)^n ∣ x) : f x = 0 := by
  have := map_dvd f h
  rwa [map_pow,map_natCast,hk,zero_dvd_iff] at this

lemma mod_zero {x} : mod p n R x = 0 ↔ (p : PadicFinish p R)^n ∣ x := by
  refine ⟨fun hx => ?_,zero_of_dvd _ (Red.kill_pow ..)⟩
  obtain ⟨y,hy⟩ := dense x n
  have h := zero_of_dvd (mod p n R) (Red.kill_pow ..) hy
  rw [map_sub,hx,zero_sub,neg_eq_zero,mod_of, Red.pow_zero_iff] at h
  replace h := map_dvd (of p R) h
  rw [map_pow,map_natCast] at h
  simpa using dvd_add hy h

lemma mod_eq {x y} :
    mod p n R x = mod p n R y ↔ (p : PadicFinish p R)^n ∣ x-y := by
  rw [← mod_zero,map_sub,sub_eq_zero]

lemma mod_map (n) (f : R →+* S) (x) :
    mod p n S (map p f x) = Red.map (p^n) f (mod p n R x) :=
  ext (f := (mod p n S).comp (map p f)) (g := (Red.map _ f).comp (mod p n R))
    (Red.whole ..) (fun _ => by simp only [RingHom.comp_apply,map_of,mod_of,Red.map_of]) x

lemma lower_mod (h : p^m ∣ p^n) (x) :
    Red.lower h (mod p n R x) = mod p m R x :=
  ext (f := (Red.lower h).comp (mod p n R)) (Red.whole ..)
    (fun _ => by rw [RingHom.comp_apply,mod_of,mod_of,Red.lower_of]) x

lemma mod_ext {x y} (h : ∀ n, mod p n R x = mod p n R y) : x = y :=
  (whole p R).eq (fun n => mod_eq.mp (h n))

lemma mod_limit (x : ∀ n : ℕ, Red (p^n) R)
    (h : ∀ n, Red.lower (pow_dvd_pow p (Nat.le_succ n)) (x (n+1)) = x n) :
    ∃ y, ∀ n, mod p n R y = x n := by
  choose a ha using fun n => mod_surj (x n)
  obtain ⟨y,hy⟩ := (whole p R).complete a (fun n => mod_eq.mp (by
    rw [ha n, ← lower_mod (pow_dvd_pow p (Nat.le_succ n)),ha,h]))
  exact ⟨y,fun n => (mod_eq.mpr (hy n)).trans (ha n)⟩

def mod₀ : PadicFinish p R →+* Red p R :=
  lift (Red.of p R) (Red.whole_one p R)

lemma mod₀_of (x : R) : mod₀ (of p R x) = Red.of p R x :=
  lift_of _ _ _

lemma mod₀_complete (x : PadicFinish p R) :
    Red.map p (of p R) (mod₀ x) = Red.of p _ x :=
  ext (f:=(Red.map p (of p R)).comp mod₀) (Red.whole_one ..)
    (fun _ => by rw [RingHom.comp_apply,mod₀_of,Red.map_of]) x

lemma lower_mod₀ (h : p ∣ p^n) (x : PadicFinish p R) :
    Red.lower h (mod p n R x) = mod₀ x :=
  ext (f := (Red.lower h).comp (mod p n R)) (Red.whole_one ..)
    (fun _ => by rw [RingHom.comp_apply,mod_of,mod₀_of,Red.lower_of]) x

lemma mod₀_map (f : R →+* S) (x : PadicFinish p R) :
    mod₀ (map p f x) = Red.map p f (mod₀ x) :=
  ext (f := mod₀.comp (map p f)) (g := (Red.map p f).comp mod₀)
    (Red.whole_one ..) (fun _ => by simp only [RingHom.comp_apply,map_of,mod₀_of,Red.map_of]) x

lemma mod₀_surj : Function.Surjective (mod₀ (p:=p) (R:=R)) := by
  intro y
  obtain ⟨x,rfl⟩ := Red.surj _ _ y
  exact ⟨_,mod₀_of x⟩

lemma mod₀_zero {x : PadicFinish p R} :
    mod₀ x = 0 ↔ (p : PadicFinish p R) ∣ x := by
  rw [← (Red.map_complete p R).1.eq_iff,mod₀_complete,map_zero,Red.zero]

end PadicFinish

variable [Fact p.Prime]

namespace Ainf

def θmod (n : ℕ) : Ainf p R →+* Red (p^n) R :=
  (PadicFinish.mod p n R).comp θ

def θ₀ : Ainf p R →+* Red p R :=
  PadicFinish.mod₀.comp θ

lemma θmod_eq (n) (x : Ainf p R) :
    θmod n x = PadicFinish.mod p n R (θ x) := by rfl

lemma θ₀_eq (x : Ainf p R) : θ₀ x = PadicFinish.mod₀ (θ x) := by rfl

lemma θ₀_red (x : Ainf p R) : θ₀ x = Tilt.atN 0 (red x) :=
  (Red.map_complete p R).1 (by rw [θ₀_eq,PadicFinish.mod₀_complete,mod_θ])

lemma θmod_map (n) (f : R →+* S) (x : Ainf p R) :
    θmod n (map p f x) = Red.map (p^n) f (θmod n x) := by
  rw [θmod_eq,θ_map,PadicFinish.mod_map,θmod_eq]

lemma θmod_full (n) (hw : Whole (p : R)) (x) :
    θmod n x = Red.of (p^n) R (full hw x) := by
  rw [θmod_eq,← of_full hw,PadicFinish.mod_of]

lemma θmod_roots (n) (x : ℕ → R) (h : ∀ i, x (i+1)^p = x i) (k) :
    θmod n (teich (Tilt.shift k (Tilt.tilt x h))) = Red.of (p^n) R (x k) := by
  rw [θmod_eq,θ_roots,PadicFinish.mod_of]

lemma θmod_ε (n) (e : Cyclo p R) (k) :
    θmod n (ε e k) = Red.of (p^n) R (e.z k) := by
  rw [θmod_eq,θ_ε,PadicFinish.mod_of]

lemma θmod_ξ (n) (e : Cyclo p R) : θmod n (ξ e) = 0 := by
  rw [θmod_eq,θ_ξ,map_zero]

lemma θmod_surj [FontaineBase p R] (n) :
    Function.Surjective (θmod n (p:=p) (R:=R)) :=
  PadicFinish.mod_surj.comp θ_surj

lemma θ₀_map (f : R →+* S) (x : Ainf p R) :
    θ₀ (map p f x) = Red.map p f (θ₀ x) := by
  rw [θ₀_eq,θ_map,PadicFinish.mod₀_map,θ₀_eq]

lemma θ₀_full (hw : Whole (p : R)) (x) :
    θ₀ x = Red.of p R (full hw x) := by
  rw [θ₀_eq,← of_full hw,PadicFinish.mod₀_of]

lemma θ₀_roots (x : ℕ → R) (h : ∀ i, x (i+1)^p = x i) (k) :
    θ₀ (teich (Tilt.shift k (Tilt.tilt x h))) = Red.of p R (x k) := by
  rw [θ₀_eq,θ_roots,PadicFinish.mod₀_of]

lemma θ₀_ε (e : Cyclo p R) (k) :
    θ₀ (ε e k) = Red.of p R (e.z k) := by
  rw [θ₀_eq,θ_ε,PadicFinish.mod₀_of]

lemma θ₀_ξ (e : Cyclo p R) : θ₀ (ξ e) = 0 := by
  rw [θ₀_eq,θ_ξ,map_zero]

lemma θ₀_surj [FontaineBase p R] :
    Function.Surjective (θ₀ (p:=p) (R:=R)) :=
  PadicFinish.mod₀_surj.comp θ_surj

lemma lower_θmod (h : p^m ∣ p^n) (x : Ainf p R) :
    Red.lower h (θmod n x) = θmod m x :=
  PadicFinish.lower_mod h (θ x)

lemma lower_θ₀ (h : p ∣ p^n) (x : Ainf p R) :
    Red.lower h (θmod n x) = θ₀ x :=
  PadicFinish.lower_mod₀ h (θ x)

lemma θ₀_φ (x : Ainf p R) : θ₀ (φ x) = θ₀ x ^ p := by
  rw [θ₀_red,red_φ,map_pow,θ₀_red]

variable [FontaineBase p R]

lemma dvd_θ (e : Cyclo p R) (x : Ainf p R) :
    (p : PadicFinish p R)^n ∣ θ x ↔ ∃ b, (p : Ainf p R)^n ∣ x - ξ e * b := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := θ_surj y
    obtain ⟨b,hb⟩ := (θ_zero e (x - (p : Ainf p R)^n*a)).mp
      (by rw [map_sub,map_mul,map_pow,map_natCast,hy,sub_self])
    exact ⟨b,a,by rw [← hb,sub_sub_cancel]⟩
  · rintro ⟨b,hb⟩
    have := map_dvd θ hb
    rwa [map_pow,map_natCast,map_sub,map_mul,θ_ξ,zero_mul,sub_zero] at this

lemma θmod_zero (e : Cyclo p R) (x : Ainf p R) :
    θmod n x = 0 ↔ ∃ b, (p : Ainf p R)^n ∣ x - ξ e * b := by
  rw [θmod_eq,PadicFinish.mod_zero,dvd_θ e]

lemma θ₀_zero (e : Cyclo p R) (x : Ainf p R) :
    θ₀ x = 0 ↔ ∃ b, (p : Ainf p R) ∣ x - ξ e * b := by
  rw [θ₀_eq,PadicFinish.mod₀_zero]
  simpa only [pow_one] using dvd_θ (n:=1) e x

end Ainf


end
end OAI.NumberTheory.Transcendence.Deep
