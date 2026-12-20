module
public import OAI.NumberTheory.ShaFiniteness.Jets.Arena
public import OAI.NumberTheory.RankCircuits.EC.Parameter
public import OAI.NumberTheory.RankCircuits.EC.Metric
public import OAI.NumberTheory.RankCircuits.EC.Extend

/-! ## Pole clearance at the distinguished primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace Jets

/-- Powers of two. -/
def Dyad (d : ℕ) : Prop := ∃ n : ℕ, d = 2 ^ n

namespace Dyad

variable {d j : ℕ}

lemma two (k : ℕ) : Dyad (2^k) := ⟨k,rfl⟩

lemma pos (h : Dyad d) : 0 < d := by obtain ⟨_,rfl⟩ := h; positivity

lemma D (u : Param) : Dyad u.D := ⟨_,u.D_dyadic⟩

lemma mul (h : Dyad d) (k : Dyad j) : Dyad (d*j) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact ⟨_,(pow_add ..).symm⟩

lemma of_dvd (h : Dyad d) (hd : j ∣ d) : Dyad j := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨_,he⟩

lemma fifteen (h : Dyad d) {P : Pt} (hp : addOrderOf P = 15) :
    addOrderOf (d • P) = 15 := by
  have hc : Nat.Coprime (addOrderOf P) d := by
    obtain ⟨_,rfl⟩ := h
    rw [hp]; exact Nat.Coprime.pow_right _ (by decide)
  rw [addOrderOf_nsmul' _ h.pos.ne', hc.gcd_eq_one, Nat.div_one, hp]

lemma unit (h : Dyad d) {E : Geo} {p : Nat.Primes} (hp : E.Good p)
    (e : ℂ ≃+* Cp p) : (World.fin e).v d = 1 := by
  obtain ⟨_,rfl⟩ := h
  rw [World.v_nat_unit]
  intro hd
  have := Nat.le_of_dvd (by decide) (p.prop.dvd_of_dvd_pow hd)
  have := hp.1
  omega

end Dyad

lemma rho_fifteen (E : Geo) {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    {P : Pt} (hp : addOrderOf P = 15) : E.rho (.fin e) P = 1 := by
  have he : ¬ p.val ∣ 3 ∨ ¬ p.val ∣ 5 := by
    by_cases h : p.val ∣ 3
    · right
      intro h'
      exact p.prop.not_dvd_one (Nat.dvd_gcd h h')
    exact .inl h
  obtain ⟨i,j,hv,hij,hj⟩ : ∃ i j : ℕ, ¬ p.val ∣ i ∧ i*j=15 ∧ ¬ 15 ∣ j :=
    he.elim (fun h => ⟨3,5,h,rfl,by decide⟩) (fun h => ⟨5,3,h,rfl,by decide⟩)
  have hg : j • P ∈ grid i := by
    rw [mem_grid, ← mul_smul, hij, ← hp, addOrderOf_nsmul_eq_zero]
  have hn : j • P ≠ 0 := by rwa [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, hp]
  mist only [E.rho_grid_unit _ ((World.v_nat_unit e i).mpr hv) hg hn]

end Jets

namespace Arena

open Jets

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : Arena E u K} {p : Nat.Primes} {z : Pt} {d : ℕ}

def Need (A : Arena E u K) (p : Nat.Primes) : Prop := p = A.p ∨ A.Hot p

lemma need (A : Arena E u K) : A.Need A.p := Or.inl rfl

lemma Need.good (hp : A.Need p) : E.Good p := by
  rcases hp with rfl|h
  · exact A.p_good
  · exact A.exc_good p h.1

lemma avoid_iff :
    A.Avoid z ↔ ∀ (p : Nat.Primes), A.Need p → ∀ (e : ℂ ≃+* Cp p) (d : ℕ), Dyad d →
      E.rho (.fin e) (d • z) = 1 := by
  constructor
  · rintro h p hp e d ⟨k,rfl⟩
    simpa only [E.delta_good e hp.good] using h p hp e k
  · intro h p hp e k
    rw [E.delta_good e (Need.good hp)]
    exact h p hp e _ (Dyad.two k)

lemma Avoid.rho (h : A.Avoid z) (hp : A.Need p) (e : ℂ ≃+* Cp p) : E.rho (.fin e) z = 1 := by
  simpa using avoid_iff.mp h p hp e _ (Dyad.two 0)

lemma Avoid.ne (h : A.Avoid z) : z ≠ 0 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp A.p))
  mist only [h.rho A.need e]

lemma Avoid.dyad (h : A.Avoid z) (hd : Dyad d) : A.Avoid (d • z) :=
  avoid_iff.mpr fun p hp e _ hn => by
    rw [← mul_smul]
    exact avoid_iff.mp h p hp e _ (hn.mul hd)

lemma Avoid.grid (h : A.Avoid z) (hd : Dyad d) {Q} (hg : Q ∈ grid d) :
    A.Avoid (z+Q) :=
  avoid_iff.mpr fun p hp e n hn => by
    have he : E.rho (.fin e) (d • n • (z+Q)) = 1 := by
      rw [smul_comm d n, smul_add d, mem_grid.mp hg, add_zero]
      exact avoid_iff.mp (h.dyad hd) p hp e n hn
    mist only [he]

lemma avoid_fifteen (A : Arena E u K) : A.Avoid A.b15 :=
  avoid_iff.mpr fun _ _ e _ hd => rho_fifteen E e (hd.fifteen A.b15_order)

end Arena

end OAI.NumberTheory.ShaFiniteness
