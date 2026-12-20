module

public import OAI.NumberTheory.RankCircuits.XL.GK.Wick
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Candles
public import OAI.NumberTheory.RankCircuits.XL.North.Global

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

variable {p : Primes} {N : ℕ} [NeZero N] {L : Subfield ℂ}
variable {x : X}


private lemma adjust {F G : Series} (hg : G ≠ 0) (e : F^p.val = G^p.val) :
    ∃ c : ℂ, F = HahnSeries.C c * G := by
  have h : (F/G)^p.val = 1 := by rw [div_pow,e,div_self (pow_ne_zero _ hg)]
  obtain ⟨i,_,hi⟩ := ((Complex.isPrimitiveRoot_exp p.val p.prop.ne_zero).map_of_injective
    (HahnSeries.C (Γ:=ℚ) (R:=ℂ)).injective).eq_pow_of_pow_eq_one h
  rw [← map_pow] at hi
  exact ⟨_, (div_eq_iff hg).mp hi.symm⟩

private lemma hue {Y : ℂ⟦X⟧} (hx : x ≠ 0) (e : qxp x = (puff N Y)^p.val)
    (hb : x ∈ based L) (hl : HasRoots L p.val)
    {a : ℂ} (ha : a ∈ L) (hs : shine x = a^p.val) :
    Y ∈ ink L.toSubring := by
  have hy : puff N Y ≠ 0 := by
    intro h
    rw [h,zero_pow p.prop.ne_zero] at e
    exact (map_ne_zero qxp).mpr hx e
  let c := (puff N Y).leadingCoeff
  have lc (n : ℕ) : ((puff N Y)^n).leadingCoeff = c^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,HahnSeries.leadingCoeff_mul,ih,pow_succ]
  rw [shine_apply,e,lc] at hs
  have cn : c ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hy
  have an : a ≠ 0 := fun z => pow_ne_zero p.val cn (by rw [hs,z,zero_pow p.prop.ne_zero])

  have hc : c ∈ L := by
    have b := hl (c/a) (by rw [div_pow,hs,div_self (pow_ne_zero _ an)])
    exact (div_mul_cancel₀ c an) ▸ mul_mem b ha
  refine mem_ink.mpr fun i => ?_
  suffices ∀ σ : Gal(ℂ/L), σ (coeff i Y) = coeff i Y by
    obtain ⟨z,hz⟩ := North.of_gal_fixed L this
    rw [← hz]; exact z.property
  intro σ
  let f := σ.toRingEquiv.toRingHom
  have fix (z) (hz : z ∈ L) : f z = z := σ.commutes ⟨z,hz⟩
  have pow : (puff N (PowerSeries.map f Y))^p.val = (puff N Y)^p.val := by
    ext r
    rw [← map_pow, ← map_pow,puff_map,map_pow,← e,fix _ (mem_based.mp hb r)]
  obtain ⟨b,eq⟩ := adjust hy pow
  have cb : c = b*c := by
    have cc : c = (puff N Y).coeff (puff N Y).order := HahnSeries.leadingCoeff_eq
    calc
      _ = (puff N (PowerSeries.map f Y)).coeff (puff N Y).order := by
        rw [puff_map, ← cc,fix _ hc]
      _ = _ := by rw [eq,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero,← cc]
  have : b = 1 := mul_right_cancel₀ cn (cb.symm.trans (one_mul _).symm)
  rw [this,map_one,one_mul] at eq
  change f _ = _
  rw [← coeff_map, puff_inj eq]


variable [Candles]

private lemma peel (hn : 3 ≤ N)
    (hx : Horiz (full N) p.val x) (hl : Light x) (hf : far x ≤ 1) :
    ∃ Y, qxp x = (puff N Y)^p.val := by
  obtain ⟨s,_,h⟩ := Candles.root hn p.prop.ne_zero hx hl
  have ho : (s^p.val).HasOrder 0 := h.reads.far_le_one.mp hf
  have ne := h.reads.ne.mpr hx.ne
  have ns : s ≠ 0 := fun z => ne (by rw [z,zero_pow p.prop.ne_zero])
  rw [LaurentSeries.hasOrder_iff_of_ne_zero ne,HahnSeries.order_pow,nsmul_eq_mul] at ho
  have ho' : s.HasOrder 0 := (LaurentSeries.hasOrder_iff_of_ne_zero ns).mpr
    (nonneg_of_mul_nonneg_right ho (by exact_mod_cast p.prop.pos))
  let Y := mk fun i => s.coeff i
  have ey : s = (Y : ℂ⸨X⸩) := by
    ext i
    by_cases hn : i < 0
    · rw [ho'.coeff_eq_zero hn, (LaurentSeries.hasOrder_coe _).coeff_eq_zero hn]
    · lift i to ℕ using le_of_not_gt hn
      rw [LaurentSeries.coeff_coe_powerSeries,coeff_mk]
  exact ⟨Y,by rw [h.reads, ey,map_pow,puff_apply]⟩


private lemma bloom (hn : 3 ≤ N)
    (hx : Horiz (full N) p.val x) (hl : Light x) {Y}
    (e : qxp x = (puff N Y)^p.val) : ∃ A, Glow N Y A := by
  obtain ⟨s,F,h⟩ := Candles.root hn p.prop.ne_zero hx hl
  have pow : qxp x = (widen N s)^p.val := by rw [h.reads, map_pow]
  have ns : widen N s ≠ 0 := fun z =>
    (map_ne_zero qxp).mpr hx.ne (by rw [pow,z,zero_pow p.prop.ne_zero])
  obtain ⟨c,ec⟩ := adjust ns (e.symm.trans pow)
  have eq : (Y : ℂ⸨X⸩) = HahnSeries.C c * s :=
    (widen N).injective (by
      change widen N _ = widen N _
      rw [map_mul,widen_C,← puff_apply,ec])
  refine glow_exists (f:=fun τ => c * F τ) (fun τ => ?_) (fun τ => ?_)
  · rw [eq]
    exact (LaurentSeries.HasSumAt.C c).mul (h.sum τ) (q_ne _ _)
  · rw [h.skew _ skew_gamma rfl]


private structure Bud (L : Subfield ℂ) (N : ℕ) (w : V p) (x : X) : Prop where
  rep : Rep p.val w x
  horiz : Horiz (full N) p.val x
  based : x ∈ based L
  light : Light x
  shine : ∃ a ∈ L, shine x = a^p.val

variable {w : V p}

omit [Candles] [NeZero N] in
private lemma Bud.shift (h : Bud L N w x)
    {y : X} (hy : y ∈ fiber N L) (hl : Light y) (hne : y ≠ 0) :
    Bud L N w (x*y^p.val) :=
  let ⟨a,ha,e⟩ := h.shine
  ⟨h.rep.shift hne,h.horiz.mul (Horiz.nth hy.1 hne),
   mul_mem h.based (pow_mem hy.2 _),h.light.mul (hl.pow _),
   _,mul_mem ha (shine_mem hy.2),by rw [map_mul,map_pow,e,mul_pow]⟩

private lemma unfurl (hn : 3 ≤ N)
    (hl : HasRoots L N) (pd : p.val ∣ N)
    (h : Bud L N w x) (hf : far x ≤ 1)
    (hi : ∀ i, IsIntegral ℤ ((qxp x).coeff i)) :
    Seen L N w := by
  obtain ⟨Y,e⟩ := peel hn h.horiz h.light hf
  obtain ⟨a,ha,hs⟩ := h.shine
  refine ⟨Y, ⟨hue h.rep.ne e h.based (hl.of_dvd pd) ha hs,
    ?_, _, h.rep,e,h.horiz.to_fiber hn hl h.based⟩, ?_⟩
  · intro i
    rw [← puff_coeff (N:=N),map_pow,← e]
    exact hi _

  · intro σ
    refine bloom (p:=p) hn ?_ (h.light.diagonal σ) ?_
    · rw [← companion_diag]
      exact h.horiz.smul_full ⟨_,rfl⟩
    · rw [← map_pow,← map_pow]
      exact puff_tint σ (by rw [map_pow,e])

variable [NumberField L]

private lemma kindle (hn : 3 ≤ N)
    (hl : HasRoots L N) (pd : p.val ∣ N)
    (h : Bud L N w x) (hf : far x ≤ 1) :
    Seen L N w := by
  obtain ⟨d,hd,hi⟩ := primitive_denominator h.light h.based
  have dc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  refine unfurl hn hl pd
    (h.shift (constX_mem_fiber.mpr (intCast_mem L d))
      (.const _) ((map_ne_zero _).mpr dc)) ?_ ?_
  · rwa [map_mul,map_pow,far_const dc,one_pow,mul_one]
  · intro i
    rw [mul_comm,← map_pow,map_mul,qxp_constX,HahnSeries.C_apply,
      HahnSeries.coeff_single_mul,sub_zero,← Nat.sub_add_cancel p.prop.pos,
      pow_succ,mul_assoc]
    exact ((isIntegral_intCast d).pow _).mul (hi _)


open Filter Topology

lemma seen_of_candles (hn : 3 ≤ N) (hd : 3 ∣ N)
    (hl : HasRoots L N) (pd : p.val ∣ N)
    (hw : At N w) (hk : p.val • w = 0) (ho : OverField L w) :
    Seen L N w := by
  obtain ⟨x,r,g,b,l,s⟩ := ho.rep_prime hn hw hk
  have h : Bud L N w x :=
    ⟨r,g,b,l,1,one_mem _,by rw [s,one_pow]⟩
  obtain ⟨y,ly,my,ny,fy⟩ := Candles.wick (hl.of_dvd hd)
  have mm : y ∈ fiber N L := ⟨full_mono hd my.1,my.2⟩
  have t : Tendsto (fun k : ℕ => far x * ((far y)^k)^p.val) atTop (𝓝 0) := by
    simpa [zero_pow p.prop.ne_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (far.nonneg y) fy).pow p.val).const_mul (far x)
  obtain ⟨k,hk⟩ := (t.eventually (ge_mem_nhds zero_lt_one)).exists
  exact kindle hn hl pd
    (h.shift (pow_mem mm k) (ly.pow k) (pow_ne_zero k ny))
    (by rw [map_mul,map_pow,map_pow]; exact hk)

end OAI.NumberTheory.RankCircuits.XL.GK
