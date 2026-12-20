module
public import OAI.NumberTheory.RankCircuits.Crystal.Spray

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s


/-! Coordinates on the multiplicative disk. -/

private def auxLog (x : ℂ) := (x-1)*(3-x)

variable {x : ℂ}

private lemma aux_size (h : v (x-1) < 1) : v (auxLog x) = v (x-1) := by
  rw [auxLog, show 3-x=2-(x-1) by ring]
  mist only [h,r.unit_two]

private lemma aux_pow (h : v (x-1) < 1) (n : ℕ) :
    v (x^n-1) ≤ v (x-1) ∧ v (auxLog (x^n) - n*auxLog x) ≤ v (x-1)^3 := by
  induction n with
  | zero => simp [auxLog]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    constructor
    · rw [show x^n*x-1=(x^n-1)*x+(x-1) by ring]
      mist only [ih,h]
    · -- L=2X-X², defect = −(2X+2Y+XY)XY
      rw [show auxLog (x^n*x) - (n+1)*auxLog x =
        auxLog (x^n)-n*auxLog x -
          (2*(x^n-1)+2*(x-1)+(x^n-1)*(x-1))*(x^n-1)*(x-1)
          by unfold auxLog; ring]
      mist only [ih,h]

lemma mul_exact (h : v (x-1) < ε^8) (n : ℕ) :
    v (x^n-1) = v n * v (x-1) := by
  have small : v (x-1) < 1 := by mist only [h,r.small]
  have tiny : v (x-1)^2 < ε^16 := by mist only [h,r.small]
  have base {y : ℂ} {m : ℕ} (hy : v (y-1) < 1) (hm : v (y-1)^2 < v m) :
      v (y^m-1) = v m * v (y-1) := by
    have a := r.aux_pow hy m
    mist only [r.aux_size hy,r.aux_size (a.1.trans_lt hy),hm,a]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    by_cases div : r.q.val ∣ n
    · obtain ⟨k,rfl⟩ := div
      have lt : k < r.q.val*k :=
        lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn) r.q.prop.one_lt
      have hm : v (x^k-1)^2 < v r.q.val := by
        mist only [r.vq,r.size,(r.aux_pow small k).1,tiny]
      rw [Nat.cast_mul,map_mul,mul_comm r.q.val k,pow_mul,
        base ((r.aux_pow small k).1.trans_lt small) hm, ih k lt, mul_assoc]
    · apply base small
      rw [show v n = 1 from (World.v_nat_unit ..).mpr div]
      mist only [small]

def fuse (n : ℕ) (x : ℂ) := (x^n-1) / (n*r.s^8)

lemma fuse_size {n : ℕ} (hn : n ≠ 0) (h : v (x-1) < ε^8) :
    v (r.fuse n x) = v (x-1) / ε^8 := by
  have hn' : v n ≠ 0 := (map_ne_zero v).mpr (by exact_mod_cast hn)
  rw [fuse,map_div₀,map_mul,map_pow,r.mul_exact h,mul_div_mul_left _ _ hn']

def floatP (t) := r.l r.beacon t + 1

lemma float_drop : r.Drop r.floatP :=
  ⟨r.beacon_star.drop_l.ell.add (E.T.ell_const _), fun t ht => by
    unfold floatP; mist only [r.beacon_star.drop_l.bd t ht]⟩

lemma float_tap {n : ℕ} (hn : n ≠ 0) :
    r.Tap (fun t => r.fuse n (r.floatP t)) :=
  ⟨ell_scale ((r.float_drop.ell.pow n).sub (E.T.ell_const _)) _,
   fun t ht => by
     have d : v (r.floatP t-1) = ρ t := by
       simpa [floatP] using r.beacon_star.l_eq (r.in_disk ht)
     rw [r.fuse_size hn (d.trans_lt ht),d]⟩

def Bubbly (x : ℂ) := r.p.Same 16 x 1

def foam (i : ℕ) := r.fuse (r.q.val ^ i)

variable {r} {y : ℂ}

namespace Bubbly

lemma deep (h : r.Bubbly x) : v (x-1) ≤ ε^16 := by
  unfold Bubbly at h; misty [h]
lemma wet (h : r.Bubbly x) : v (x-1) < ε^8 := by
  mist only [h.deep,r.small]

lemma tight (h : r.Bubbly x) : r.p.Tight 0 x :=
  Fog.Same.tight h r.p.t1 (by decide)

lemma float (h : r.Bubbly x) : ∃ t, r.Deep t ∧ r.floatP t = x := by
  obtain ⟨t,d,e⟩ := r.beacon_star.deep_surj h.deep
  exact ⟨t,d,by simp [floatP,e]⟩

lemma mul (h : r.Bubbly x) (k : r.Bubbly y) : r.Bubbly (x*y) := by
  simpa [Bubbly] using Fog.Same.prod h k r.p.b1 k.tight.down

lemma foam (h : r.Bubbly x) (i : ℕ) : r.p.B 8 (r.foam i x) := by
  unfold Rain.foam
  misty [h.deep,r.small,r.fuse_size (pow_ne_zero i r.q.prop.ne_zero) h.wet]

lemma foam_mul (h : r.Bubbly x) (k : r.Bubbly y) (i : ℕ) :
    r.p.Same i (r.foam i (x*y)) (r.foam i x + r.foam i y) := by
  have e : r.foam i (x*y) - (r.foam i x + r.foam i y) =
      (x^(r.q.val^i)-1) * r.foam i y := by
    unfold Rain.foam fuse; rw [mul_pow]; ring
  rw [Fog.Same,e]
  refine Fog.B.rmul ?_ ((k.foam i).mono (by decide))
  apply Fog.B.mono (i:=16*i) _ (by omega)
  rw [Fog.B,r.p.r_mul]
  change v _ ≤ _
  have q : v r.q.val = r.p.r 16 := by misty [r.vq,r.size]
  rw [r.mul_exact h.wet,Nat.cast_pow,map_pow,q]
  mist only [h.deep,r.small,r.p.rpos 16]

end Bubbly

open Series

variable {X : Type*} {S : Series r.p X ℕ} {f : X → ℂ} {d n i : ℕ}

lemma defoam (h : ∀ x, r.Bubbly (f x))
    (repr : (S.soft n).Fr d (fun x => r.foam i (f x))) :
    (S.soft n).Fr (n*d) f := by
  choose t dt e using fun x => (h x).float
  exact ((r.float_tap (pow_ne_zero i r.q.prop.ne_zero)).fr r.float_drop dt
    (repr.congr (fun x => by rw [e]; rfl))).congr (fun x => (e x).symm)

/-- Recover a possibly inseparable root at a cost in scaling and precision. -/
lemma recover_root {N : ℕ}
    (h : ∀ x, r.Bubbly (f x))
    (hn : ε^16 ≤ v N)
    (repr : (S.soft (24*n+n)).Fr d (fun x => (f x)^N)) :
    (S.soft (24*n+n)).Fr (n*d) (fun x => r.s^(24*n) * f x) := by
  choose t dt e using fun x => (h x).float
  have b : r.p.B 0 (r.s^24 / (N*r.s^8)) := by misty [hn,r.small]
  have ne : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero,map_zero] at hn
    mist only [hn,r.small]
  refine ((r.float_tap ne).fr_scaled r.float_drop dt ?_).congr fun x => by rw [e]
  refine (((repr.sub (fr_c r.p.b1)).inflate (by omega)).smul b).congr fun x => ?_
  rw [e,fuse]
  change _ = r.s^24 / (N*r.s^8) * ((f x)^N-1)
  ring

variable {g : Grid J.d} {a : r.page.Pole}

lemma spray_foam {f : Grid J.d → ℂ} (h : ∀ x, r.Bubbly (f x))
    (rep : (r.spray a g (n+8)).At d f) :
    (r.spray a g n).At (n*d) (fun x => r.foam i (f x)) := by
  choose t dt e using fun x => (h x).float
  have l := spray_div (n:=n) (i:=8) (rep.sub at_one)
    (fun x => Fog.B.mono (h x) (by decide))
  have k : (r.spray a g n).At d (fun x => r.key r.beacon (t x)) :=
    l.congr fun x => by
      change _ = (f x - 1) / _
      rw [← e]; simp [floatP,key]
  exact (r.beacon_star.key.at_drop
    (r.float_tap (pow_ne_zero i r.q.prop.ne_zero)).drop dt k).congr
      fun x => by rw [e]; rfl

/-- Multiplicative integration via bubble products coded on two adjacent poles.
E.g., given halos at ± the same tiny point. -/
theorem foam_collect {f u : Grid J.d → ℂ} (h : ∀ x, r.Bubbly (f x))
    (k : ∀ x, r.Bubbly (u x))
    (pos : 0 < d) (lim : 4*((n+1)*d) < J.d^2)
    (products : ∀ g, (r.spray a g (n+1+8)).At d (fun x => f (x+g)*u x))
    (same : (r.sparse a (n+1+8)).At d (fun x => f x*u x)) :
    (r.soft n).Fr (n*((n+1)*d+6)) f := by
  refine defoam (i:=n+1) h (collect_small a (by positivity) lim
    (fun x => ((h x).foam _).mono (by decide)) (fun g _ => ?_))
  have p := spray_foam (i:=n+1) (fun x => (h _).mul (k x)) (products g)
  have s := spray_foam (i:=n+1) (fun x => (h x).mul (k x)) (spray_left (g:=g) same)
  refine (p.sub s).near fun x => ?_
  simpa using (((h (x+g)).foam_mul (k x) (n+1)).sub ((h x).foam_mul (k x) _)).symm

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
