module
public import OAI.NumberTheory.RankCircuits.EC.Job
public import OAI.NumberTheory.RankCircuits.EC.Fiber
public import OAI.NumberTheory.RankCircuits.Place.Frobenius

/-!
# Quadratic sign
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {p : Nat.Primes}

lemma Base.flip_false_iff_square (E : Base) :
    E.flip p = false ↔ IsSquare (E.rad : ZMod p.val) := by simp [Base.flip]

lemma RF.square_fixed_iff {x : RF p} {d : ℤ} (h : x^2 = d) :
    x^p.val = x ↔ IsSquare (d : ZMod p.val) := by
  rw [RF.pow_fixed,isSquare_iff_exists_sq]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c,(modMap p).injective (by rw [map_pow,map_intCast,h])⟩
  · rintro ⟨c,e⟩
    have eq : (modMap p c)^2 = x^2 := by rw [h,←map_pow,←e,map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with z|z
    · exact ⟨_,z⟩
    · exact ⟨-c,by rw [map_neg,z,neg_neg]⟩

namespace Job.Radicand
variable {E : Env} (J : Job E)

def root : J.K := J.read E.root

lemma incl_root : J.incl (root J) = E.root := J.incl_read J.root_mem

lemma root_sq : root J ^ 2 = (E.rad : J.K) :=
  J.incl.injective (by rw [map_pow,map_intCast,incl_root,E.root_sq])

lemma root_ne : root J ≠ 0 := by
  intro z
  exact E.rad_ne (Int.cast_eq_zero (α := J.K) |>.mp (by rw [←root_sq,z]; ring))

lemma root_cases (σ : J.Gal) :
    σ (root J) = root J ∨ σ (root J) = -root J :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←map_pow,root_sq,map_intCast])

lemma root_unit (hd : ¬ (p.val : ℤ) ∣ E.rad) (V : FinEmb J.K p) :
    ‖V (root J)‖ = 1 := by
  rw [←J.fin_incl,incl_root,←World.v_fin]
  mist only [congrArg (World.fin (J.fin V)).v E.root_sq,
    (World.v_int_unit (J.fin V) _).mpr hd]

lemma frob_fix_iff (hp : p ∉ E.bad) {V : FinEmb J.K p} {σ : J.Gal}
    (h : IsFrobenius V σ) :
    σ (root J) = root J ↔ E.flip p = false := by
  have unit := root_unit J (E.clean_rad p hp) V
  let v := (World.fin (J.fin V)).v
  have u : v (J.incl (root J)) = 1 := by unfold v; rw [World.v_fin,J.fin_incl,unit]
  obtain ⟨x,hx⟩ := Red.of_int _ u.le
  have sq : x^2 = E.rad := (hx.pow 2).transfer (Red.int ..)
    (by rw [incl_root,E.root_sq])
  have red : Red (J.fin V) (J.incl (σ (root J))) (x^p.val) :=
    (hx.pow _).close (by
      rw [World.v_fin,map_sub,map_pow,J.fin_incl,J.fin_incl]
      exact h _ unit.le)

  rw [Base.flip_false_iff_square,←RF.square_fixed_iff sq]
  constructor
  · exact fun e => red.transfer hx (by rw [e])
  · intro e
    apply (root_cases J σ).resolve_right
    intro n
    have eq := red.transfer hx.neg (by rw [n,map_neg])
    rw [e,eq_neg_iff_add_eq_zero,←two_mul] at eq
    exact mul_ne_zero ((E.clean_good _ hp).smooth (RF p)).two (hx.unit.mpr u) eq

lemma frob_root (hp : p ∉ E.bad) {V : FinEmb J.K p} {σ : J.Gal}
    (h : IsFrobenius V σ) :
    σ (root J) = if E.flip p then -root J else root J := by
  rcases root_cases J σ with e | e
  · simp [e,(frob_fix_iff J hp h).mp e]
  · split
    · exact e
    · rename_i n; exact (frob_fix_iff J hp h).mpr (by simpa using n)

end Job.Radicand
end OAI.NumberTheory.RankCircuits.EC
