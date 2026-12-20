module
public import OAI.NumberTheory.RankCircuits.Crystal.Iris
public import OAI.NumberTheory.RankCircuits.Crystal.BottleUses
public import OAI.NumberTheory.RankCircuits.EC.Froben

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Forecast
open NSA

open EC Square Deck
variable {E : Env} {J : Job E}
lemma hasse_strict (p : Nat.Primes) (h : p ∉ E.bad) :
    E.tr p ^ 2 + 1 ≤ 4 * p.val := by
  rcases (E.clean_good p h).hasse.lt_or_eq with lt|eq
  · omega
  have pp : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.prop
  obtain ⟨z,hz⟩ := pp.dvd_of_dvd_pow (show (p.val : ℤ) ∣ E.tr p ^ 2 by rw [eq]; rw [mul_comm]; simp)
  rw [hz,mul_pow,pow_two (p.val : ℤ),mul_assoc,mul_comm 4] at eq
  have dz : (p.val : ℤ) ∣ 4 := ⟨_, mul_left_cancel₀ pp.ne_zero eq.symm⟩
  linarith [Int.le_of_dvd (by decide) dz, E.clean_large p h]

/-- Frobenius order; junk (imaginary) at bad primes. -/
def gust (E : Env) (p : Nat.Primes) : Burst where
  q := p.val
  tr := if p ∈ E.bad then 0 else E.tr p
  hasse := by split; · linarith [p.prop.one_lt]
              exact hasse_strict p ‹_›

lemma trace_gust (r : Rain J) : (gust E r.q).tr = E.tr r.q := by simp [gust,r.clean]

def strain (J : Job E) (i : Focus J.K) : AddAut (Grid J.d) := J.strain i.frob
def grow (J : Job E) (i : Focus J.K) (α : (gust E i.p).Order) : Grid J.d →+ Grid J.d :=
  α.re • AddMonoidHom.id _ + α.im • (strain J i).toAddMonoidHom

def bud (J : Job E) (i : Focus J.K) : Grid J.d →+ Grid J.d := grow J i (star (gust E i.p).gen)

variable [PlaceAPI] (r : Rain J)

abbrev eye := Focus.here r.emb

lemma is_frob : IsFrobenius r.emb (eye r).frob := by
  intro x hx
  have h := PlaceAPI.frobeniusAt_spec (focusEmb r.emb) x (by simpa [focusEmb_norm])
  rw [←map_pow,←map_sub,focusEmb_norm,map_sub,map_pow] at h
  exact h

omit [PlaceAPI] in lemma same {x y} (h : r.w.v (x-y) ≤ (r.q.val:ℝ)⁻¹) :
    r.p.Same 16 x y := by
  rw [←r.size] at h
  exact h

def freeze : r.Winter where
  σ := J.act (eye r).frob
  tr := (gust E r.q).tr
  hasse := (gust E r.q).hasse
  frost _ hx le := same r (J.froben_le r.clean (is_frob r) hx le)
  char P hp := by
    rw [trace_gust,Rain.Deep,r.size,← E.rho_neg]
    convert J.froben_char r.clean (is_frob r) hp using 2
    abel
  kummer i j := by
    rw [trace_gust]
    obtain ⟨A,B,a,b,c,d,h⟩ := J.froben_poly r.clean (is_frob r) i j
    refine ⟨A,B,a,b,c,d, fun P hp ne Q eq nz => ?_⟩
    rw [mul_comm]
    exact (h P hp Q eq ne nz).imp r.p.teq.mpr (same r)


lemma grow_eq (α : (gust E r.q).Order) (x) : grow J (eye r) α x = (freeze r).action α x := rfl
lemma strain_eq (x) : strain J (eye r) x = (freeze r).pi x := Subtype.ext ((freeze r).pi_val x).symm
lemma grow_dual_here (α) (x y) :
    J.bow (grow J (eye r) α x) y = J.bow x (grow J (eye r) (star α) y) :=
  J.incl.injective ((freeze r).dual α x y)

theorem viable (J : Job E) (i : Focus J.K) (h : J.Test i.p) :
    (∃ ψ : (gust E i.p).Order →+* Module.End ℤ (Grid J.d),
      ∀ α x, ψ α x = grow J i α x) ∧
    (∀ α x y, J.bow (grow J i α x) y = J.bow x (grow J i (star α) y)) := by
  obtain ⟨r,rfl⟩ : ∃ r : Rain J, i = eye r := by
    refine ⟨⟨i.p,h,i.emb⟩, ?_⟩
    rcases i with ⟨p,v,hv⟩; simp [eye,Focus.here,hv]
  exact ⟨⟨(freeze r).action, fun _ _ => rfl⟩, grow_dual_here r⟩

omit [PlaceAPI] in
lemma grow_gen (J : Job E) (i : Focus J.K) (x) :
    grow J i (gust E i.p).gen x = strain J i x := by simp [grow,Burst.gen]

theorem bud_dual (J : Job E) (i : Focus J.K) (h : J.Test i.p) (x y) :
    J.bow (bud J i x) y = J.bow x (strain J i y) := by
  rw [bud,(viable J i h).2,star_star,grow_gen]

end OAI.NumberTheory.RankCircuits.Crystal.Forecast
