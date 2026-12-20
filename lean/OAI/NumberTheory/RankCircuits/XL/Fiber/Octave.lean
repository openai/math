module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Tint

/-!
# Reading at a sail

We begin with the residue read and in particular its kernel at mast,
needed as `R` in Glacier.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

/-- Exponents for representatives. -/
def Octave (p : Primes) (n : ℕ) := ∃ k : ℕ, n = p.val ^ k

namespace Octave

lemma one : Octave p 1 := ⟨0,(pow_zero _).symm⟩
lemma pow (p : Primes) (k) : Octave p (p.val ^ k) := ⟨k,rfl⟩

lemma pos (e : Octave p n) : 0 < n := by
  obtain ⟨_,rfl⟩ := e; exact pow_pos p.2.pos _

lemma ne (e : Octave p n) : n ≠ 0 := e.pos.ne'

lemma mul (e : Octave p n) (h : Octave p d) : Octave p (n*d) := by
  obtain ⟨_,rfl⟩ := e; obtain ⟨_,rfl⟩ := h; exact ⟨_,(pow_add ..).symm⟩

lemma cool (e : Octave p n) (h : p ≠ q) : Cool q n := by
  obtain ⟨_,rfl⟩ := e; exact chill h _

end Octave

lemma rerep {g} (r : Rep n w f) (s : Rep n w g) (h : n ≠ 0) :
    ∃ a, a ≠ 0 ∧ f = g * a ^ n := by
  obtain ⟨a,e⟩ := (r.eq_iff s h).mp rfl
  exact ⟨a, by rintro rfl; exact (div_ne_zero r.ne s.ne) (e.symm.trans (zero_pow h)), by rw [e,mul_div_cancel₀ _ s.ne]⟩

/-- Kernel of the residue read at a global vertex. -/
def hushAt (p : Primes) (m : Span X) : AddSubgroup (V p) where
  carrier := {w | ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ x, Tint m f (x^n)}
  zero_mem' := ⟨_,.one,_,.one,1,by rw [one_pow]; exact .one⟩
  neg_mem' := by
    rintro _ ⟨_,e,_,r,x,h⟩
    exact ⟨_,e,_,r.neg,x⁻¹,by rw [inv_pow]; exact h.inv⟩
  add_mem' := by
    rintro _ _ ⟨n,e,_,r,x,h⟩ ⟨d,k,_,s,y,g⟩
    have t := s.raise n
    rw [mul_comm] at t
    refine ⟨_,e.mul k,_,(r.raise d).add t,x*y,?_⟩
    rw [mul_pow,pow_mul x,pow_mul' y]
    exact (h.pow d).mul (g.pow n)

lemma hush_at {m x} (e : Octave p n) (r : Rep n w f) (h : Tint m f (x^n)) :
    w ∈ hushAt p m :=
  ⟨_,e,_,r,_,h⟩

lemma Fine.hushed {R m} (t : Fine q ⊤ R m) (pq : p ≠ q) (h : w ∈ hushAt p m)
    (ne : n ≠ 0) (r : Rep n w f) :
    ∃ x, Tint m f (x^n) := by
  obtain ⟨d,e,g,s,x,h⟩ := h
  have r' := r.raise d
  rw [mul_comm] at r'
  obtain ⟨a,ha,z⟩ := rerep r' (s.raise n) (mul_ne_zero e.ne ne)
  have : Tint m (f ^ d) (((x*a)^n)^d) := by
    rw [z,← pow_mul',mul_pow,pow_mul x]
    exact (h.pow n).mul (Tint.refl (pow_ne_zero _ ha))
  obtain ⟨u,_,k⟩ := t.compare (e.cool pq) (Span.mem_top _) (Span.mem_top _) this
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (u.toMul : ℂ) (Nat.pos_of_ne_zero ne)
  exact ⟨x*a*constX c, by rw [mul_pow,← map_pow,hc]; exact k⟩

/-- Kernel at mast, for `R` in Glacier. -/
abbrev asleep (p q : Primes) := hushAt p (mast q).dust

lemma helm_cv (g : Reel q) : cxCV (helm g) = Glacier.tab q g.1 (Reel.det g) :=
  Duo.ext (show (helm g).ga = hereG q _ by rw [helm_ga,hereG_kin])
    (show resC (helm g).base = 1 by rw [helm_base,map_one])

lemma dawn_cv (q) : cxCV (dawn q) = Glacier.skid q := gust_cv ..

variable [FiberAPI]

lemma Sends.hush {a : CX} {l m} (s : Sends a l m) (h : w ∈ hushAt p l) :
    cxCV a • w ∈ hushAt p m := by
  obtain ⟨_,e,_,r,x,h⟩ := h
  exact hush_at e (r.smul a) (x := a • x) (by rw [← smul_pow']; exact h.move s)

namespace Asleep

lemma residue (a : CV) (τ) (b : a.base = North.loc q τ) (up : (evG q a.ga).c = 0)
    (w : V p) (h : w ∈ asleep p q) :
    a • w ∈ asleep p q := by
  have g := gust_mem a τ b
  have h := ((mast q).dust_move g).hush h
  rwa [Mast.pinned g up, gust_cv] at h

lemma normalized (q) (w : V p) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ glow q f = 1 := by
  obtain ⟨_,_,k,f,r,_⟩ := at_cover w
  have e := Octave.pow p k
  obtain ⟨c,_,h⟩ := Passive.gauss_value (reduces q).nonarch
    (show f⁻¹ ∈ based ⊤ by rw [based_top]; trivial)
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c e.pos
  rw [← glow_eq, ← glow_const,map_pow] at h
  have ne : constX a ≠ 0 := by mist only [e.pos,r.ne,h]
  exact ⟨_,e,_,r.shift ne,by mist only [h,r.ne]⟩

lemma power (a : CX) (d : ℕ) (law : ∀ f, glow q f ≤ 1 → glow q (a • f - f^d) < 1)
    (w : V p) : cxCV a • w - d • w ∈ asleep p q := by
  obtain ⟨_,e,_,r,h⟩ := normalized q w
  refine hush_at e ((r.smul a).sub (r.nsmul d)) (x := 1) ?_
  rw [one_pow]
  apply Tint.make (mast q).center_ring
  rw [div_one,div_sub_one (pow_ne_zero _ r.ne),(mast q).mem_dust]
  change glow q _ < 1
  mist only [h,law _ h.le]

lemma upper (w : V p) (x) :
    Glacier.slot q _ (GL2.det_upper x) • w - w ∈ asleep p q := by
  simpa only [leeward,stride_cv,one_smul] using
    power (q := q) (leeward x) 1 (fun _ => by rw [pow_one]; exact leeward_small x) w

lemma inert (w : V p) (τ) (i : τ ∈ inertia q) :
    Glacier.bow q τ i • w - w ∈ asleep p q := by
  simpa only [croon_cv i,one_smul] using
    power (q := q) (croon q τ) 1 (fun _ => by rw [pow_one]; exact croon_small i) w

lemma froben (w : V p) :
    Glacier.skid q • w - q.val • w ∈ asleep p q := by
  rw [← dawn_cv]
  exact power _ _ (fun _ => Dawn.power) w

lemma every (h : w ∈ Glacier.invisible q (asleep p q)) (s : Sail q) :
    w ∈ hushAt p s.dust := by
  obtain ⟨g,rfl⟩ := whirl_cover s
  have k := h _ (Reel.det g⁻¹)
  rw [← helm_cv,map_inv,map_inv] at k
  simpa only [smul_inv_smul,whirl] using ((mast q).dust_move (helm_harbor g)).hush k

end Asleep
end OAI.NumberTheory.RankCircuits.XL.Fiber
