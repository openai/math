module

public import OAI.NumberTheory.RankCircuits.XL.GK.Puff
public import OAI.NumberTheory.RankCircuits.XL.GK.UFD
public import OAI.NumberTheory.RankCircuits.XL.GK.Room
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Kummer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

def port (N : ℕ) [NeZero N] (R : Subring ℂ) : R⟦X⟧ →+* Series :=
  (puff N).comp (PowerSeries.map R.subtype)

lemma port_inj {N} [NeZero N] {R} : Function.Injective (port N R) :=
  puff_inj.comp (map_injective R.subtype Subtype.val_injective)

/-- The two valuation/expansion inputs for local reading. -/
class Canvas : Prop where
  frac {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {L} [NumberField (↥(L : Subfield ℂ))] (hL : HasRoots L N)
    (q : Primes) {f : X} (hf : f ∈ fiber N L) :
    fraction (port N (stock L q)) (qxp f)
  horizontal {N : ℕ} (hN : 3 ≤ N)
    {L} [NumberField (↥(L : Subfield ℂ))] (hL : HasRoots L N)
    (v : ValuationSubring (fiber N L))
    (h : ∀ c : ℂ, ∀ hc : c ∈ L,
      (⟨constX c, (constX_mem_fiber (N:=N)).mpr hc⟩ : fiber N L) ∈ v)
    {n} (f : fiber N L) (hf : Horiz (fiber N L) n f) :
    ∃ z : fiber N L, z ≠ 0 ∧ (f / z^n) ∈ v ∧ (f / z^n)⁻¹ ∈ v


/-- Series G encodes class w: G^p expands a representative at width N.
Not requiring exact-level membership makes transport easy. -/
def Mark (N : ℕ) [NeZero N] {p : Primes} (w : V p) (G : ℂ⟦X⟧) : Prop :=
  ∃ f, Rep p.val w f ∧ qxp f = (puff N G)^p.val

/-- A particularly well-behaved name for a class. -/
structure Fine (L : Subfield ℂ) (N : ℕ) [NeZero N] {p : Primes}
    (w : V p) (G : ℂ⟦X⟧) : Prop where
  ink_mem : G ∈ ink L.toSubring
  integral : ∀ i, IsIntegral ℤ (coeff i (G^p.val))
  witness : ∃ f, Rep p.val w f ∧ qxp f = (puff N G)^p.val ∧ Horiz (fiber N L) p.val f

variable {N : ℕ} [NeZero N] {p : Primes} {w : V p} {G : ℂ⟦X⟧} {L : Subfield ℂ}

lemma Fine.mark (h : Fine L N w G) : Mark N w G :=
  let ⟨f,hf,e,_⟩ := h.witness
  ⟨f,hf,e⟩

lemma Mark.ne (h : Mark N w G) : G ≠ 0 := by
  obtain ⟨f,hf,e⟩ := h
  rintro rfl
  rw [map_zero,zero_pow p.prop.ne_zero] at e
  exact (map_ne_zero qxp).mpr hf.ne e

lemma Mark.kill (h : Mark N w G) : p.val • w = 0 :=
  let ⟨_,hf,_⟩ := h
  hf.kill


open NumberField in
private lemma constant_apart [NumberField L] {q}
    {P : (stock L q)⟦X⟧} (hP : Prime P) (hs : slanted P)
    {c : ℂ} (hc : c ∈ L) : qxp (constX c) ∈ apart (port N (stock L q)) hP := by
  obtain ⟨x,y,hy,e⟩ := IsFractionRing.div_surjective (𝓞 L) (⟨c,hc⟩ : L)
  have sub (a : 𝓞 L) : lamp L a ∈ stock L q :=
    mem_stock.mpr ⟨lamp_mem a, atP_of (lamp_integral a)⟩
  have hn : lamp L y ≠ 0 := (map_ne_zero_iff _ lamp_injective).mpr
    (nonZeroDivisors.ne_zero hy)
  have e' : lamp L x / lamp L y = c := by
    change L.subtype _ / L.subtype _ = c
    rw [← map_div₀,e]
    rfl
  refine ⟨C ⟨_,sub x⟩, C ⟨_,sub y⟩,
    hs _ (fun h => hn (congrArg Subtype.val h)),?_⟩
  rw [qxp_constX, port, RingHom.comp_apply, map_C, RingHom.comp_apply,map_C,
    puff_C,puff_C,← map_mul]
  exact congrArg HahnSeries.C ((div_eq_iff hn).mp e').symm


lemma Fine.fleck [Canvas] [NumberField L] (h : Fine L N w G)
    (hN : 3 ≤ N) (hL : HasRoots L N) (q : Primes) :
    ∃ b, Fleck (stock L q) p.val 1 (G^p.val) b := by
  have : G^p.val ∈ ink (stock L q) :=
    mem_ink.mpr fun i => mem_stock.mpr
      ⟨mem_ink.mp (pow_mem h.ink_mem _) i, atP_of (h.integral i)⟩
  obtain ⟨A,ha⟩ := this
  have hn : A ≠ 0 := fun e => pow_ne_zero p.val h.mark.ne (by rw [← ha,e,map_zero])
  rw [← ha]
  refine origin_fleck p.prop.ne_zero hn ?_
  obtain ⟨f,_,e,hf⟩ := h.witness
  let y : fiber N L := ⟨f,hf.mem⟩
  let j := qxp.toRingHom.comp (fiber N L).subtype
  have fr (z) : fraction (port N (stock L q)) (j z) :=
    Canvas.frac hN hL q z.property
  intro P hP hs
  obtain ⟨z,nz,hz,hz'⟩ := Canvas.horizontal hN hL
    (apartVal port_inj hP fr) (fun _ hc => constant_apart hP hs hc) y hf
  have ny : y ≠ 0 := fun e => hf.ne (congrArg Subtype.val e)
  change j (_⁻¹) ∈ apart _ hP at hz'
  rw [map_inv₀] at hz'
  refine cavity_apart port_inj hP (fr z) hz hz'
    ((map_ne_zero j).mpr (div_ne_zero ny (pow_ne_zero _ nz))) ?_
  rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ nz),
    port, RingHom.comp_apply, ha, map_pow, ← e]
  rfl


lemma stock_mono {E : Subfield ℂ} (q) (hle : L ≤ E) : stock L q ≤ stock E q :=
  fun _ h => mem_stock.mpr ⟨hle (mem_stock.mp h).1,(mem_stock.mp h).2⟩

lemma Mark.zero (h : Mark N (0 : V p) G) : ∃ g, qxp g = puff N G := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,rfl⟩ := hf.of_zero
  have hg' : qxp g ^ p.val ≠ 0 := by
    rw [← map_pow]; exact (map_ne_zero _).mpr hf.ne
  rw [map_pow] at e
  have he : (puff N G / qxp g) ^ p.val = 1 := by
    rw [div_pow,← e,div_self hg']
  have : NeZero p.val := ⟨p.prop.ne_zero⟩
  have hp := (Complex.isPrimitiveRoot_exp p.val p.prop.ne_zero).map_of_injective
    (qxp.toRingHom.comp constX).injective
  obtain ⟨i,_,ei⟩ := hp.eq_pow_of_pow_eq_one he
  refine ⟨(constX (Complex.exp (2 * Real.pi * Complex.I / p.val)))^i*g, ?_⟩
  rw [map_mul,map_pow]
  exact ((div_eq_iff (fun e => hg' (by rw [e, zero_pow p.prop.ne_zero]))).mp ei.symm).symm


lemma Mark.clean [Canvas] [NumberField L] (h : Mark N (0 : V p) G)
    (hg : G ∈ ink L.toSubring) (hpow : G^p.val ∈ ink (stock L p)) :
    G ∈ ink (stock L p) := by
  obtain ⟨g,e⟩ := h.zero
  obtain ⟨m,hm,hgm⟩ := full_cover g
  let d : ℕ+ := ⟨3*m, by omega⟩
  obtain ⟨E,hE,hle,hr,_⟩ := adjoin_mu L (N*d)
  have hge : g ∈ fiber (N*d) E := ⟨full_mono
    (dvd_mul_of_dvd_right (dvd_mul_left m 3) N) hgm,
    based_mono hle (puff_based hg e)⟩
  have hd : 3 ≤ N*d := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (NeZero.pos N))
    exact Nat.le_mul_of_pos_right _ hm
  have ht : expand d.val d.pos.ne' G ∈ ink (stock E p) := by
    apply ink_of_fraction_root (puff_inj (N:=N*d)) p.prop.ne_zero
    · rw [puff_expand, ← e]
      exact Canvas.frac hd hr p hge
    · rw [← map_pow]
      exact ink_expand (ink_mono (stock_mono p hle) hpow) _ _
  refine mem_ink.mpr fun i => ?_
  have hi := mem_ink.mp ht (d.val*i)
  rw [coeff_expand,ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ d.pos] at hi
  exact mem_stock.mpr ⟨mem_ink.mp hg i,(mem_stock.mp hi).2⟩

end OAI.NumberTheory.RankCircuits.XL.GK
