/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Bound
public import OAI.NumberTheory.RankCircuits.Pool.Rebate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}


structure DeepLink (q : k.Sweep I) (m : Scale) (i j : I) : Prop where
  link : q.Link i j
  le : m ≤ k.f
  regular : (q.s i).Good m
  deep : m.Tiny (q.s j).nu⁻¹
  clear : m.Tiny (q.err i j)


section
/-- Card good on all cuts for linkage, with energy controlled more strongly. -/
structure Affordable (q : k.Sweep I) (m : Scale) (i) (Y : q.Card i) : Prop where
  fits : Y.Fits m
  paid : k.PaidFlag (q.s i) Y
  energy : m.Mod (k.energy (q.s i) Y)
end

namespace DeepLink

variable {m : Scale} {i j : I} (l : q.DeepLink m i j)
include l

theorem tiny_tol : m.Tiny (q.tolerance i j) := by
  xrtrop only [l.le,l.clear,l.link.tolerance_ok]

theorem huge : m.Tiny ((q.pool i j).volumeUnit.val)⁻¹ := by
  xrtrop only [l.link.volume,l.link.tolerance_ok,q.μ_ok i,q.ν_ok j,l.le,l.deep,l.regular]

variable [Soundness]

theorem length {U} (p : k.Paid (q.s i) U) :
    ((q.poolH i j U).dim / (q.pool i j).volumeUnit).val =ₐ[m.v]
    (U.dim / (z.X (q.s i)).volumeUnit).val := by
  have e : (q.poolH i j U).dim / (q.pool i j).volumeUnit -
      U.dim / (z.X (q.s i)).volumeUnit ≼ q.tolerance i j :=
    l.link.cross.high_length_err (by xtrop only) Link.reads Link.logs
      (p.stable (q.good_f i))
  xrtrop only [l.tiny_tol,e]

private theorem rebate {U V} (p : k.Paid (q.s i) U) (s : k.Paid (q.s i) V) :
    let a := k.body (q.s i) 0
    let f := q.poolH i j
    let vol := (q.pool i j).volumeUnit
    ((f (U ⊔ V)).leak (f U ⊔ f V) / vol).val ≤ₐ[m.v] (-(a.d U + a.d V) / vol).val := by
  intro a f vol
  let g := Hom.id (z.X (q.s i))
  have grade := (Curve.Sound.arrow_id a).grade_rebate U V (by xtrop +zetaDelta only [p])
    (by xtrop +zetaDelta only [s])
  have pos (B) : m.Mod (max (a.d B).val 0) := k.body_positive l.le l.regular B
  have bill : (f (U ⊔ V)).leak (f U ⊔ f V) ≤ a.rebate a g U V :=
    Station.poolHigh_rebate k (L := q.s j)
      (fun _ h => pays_link h) (fun _ h => k.coat_big (l.link.big h)) 0 U V
  xrtrop +cash +zetaDelta only [grade,l.le,l.huge,(q.pool i j).volumeUnit_pos,
    bill,pos (g.stop U V),pos (g.pass U V)]

private theorem cut {U V} (p : k.Paid (q.s i) U) (s : k.Paid (q.s i) V) :
    let a := k.body (q.s i) 0
    let f := q.poolH i j
    let vol := (q.pool i j).volumeUnit
    let diff := (U.leak V / (z.X (q.s i)).volumeUnit - (f U).leak (f V) / vol).val
    0 ≤ₐ[m.v] diff ∧ diff ≤ₐ[m.v] (-(a.d U + a.d V) / vol).val := by
  intro a f vol
  dsimp only
  have e := l.rebate p s
  change ((f (U ⊔ V)).leak (f U ⊔ f V) / vol).val ≤ₐ[m.v]
    (-(a.d U + a.d V) / vol).val at e
  have eq := Sub.leak_eq (f (U ⊔ V)) (f U ⊔ f V)
  rw [sup_eq_left.mpr (sup_le (f.mono le_sup_left) (f.mono le_sup_right))] at eq
  rw [Sub.leak_eq,Sub.leak_eq,sub_div,sub_div]
  rw [eq,sub_div] at e
  have nn : 0 ≤ ((f (U ⊔ V)).leak (f U ⊔ f V)) / vol :=
    div_nonneg (Sub.leak_nonneg ..) (volumeUnit_pos _).le
  rw [eq,sub_div] at nn
  xrtrop +cash +zetaDelta only [e,nn,l.length s,l.length (p.sup (q.good_f i) s)]

variable {X Y : q.Card i}

omit [Soundness] in
private theorem bill_mod (p : q.Affordable m i X) :
    m.Mod ((k.body (q.s i) 0).dg X) := by
  xrtrop only [p.energy,l.le,l.regular,k.energy_degree (q.good_f i) X]

private theorem match_zero (p : q.Affordable m i X) (s : q.Affordable m i Y) :
    ((q.poolH i j).map X).nowe ((q.poolH i j).map Y) 0 =ₐ[m.v] X.nowe Y 0 := by
  obtain ⟨b,n,bm,h,k'⟩ := p.fits.both s.fits
  have r : Span z.G (-b) b :=
    ⟨by cash only [n],by xtrop only [l.le,bm],by xtrop only [l.le,bm]⟩
  have : m.ModMass r.measure := ⟨by unfold Span.measure; xtrop only [l.le,bm]⟩
  let f := q.poolH i j
  let a := k.body (q.s i) 0
  let v := (q.pool i j).volumeUnit
  have lo : 0 ≤ₐ[m.v] (X.nowe Y 0 - (f.map X).nowe (f.map Y) 0).val := by
    rw [Flag.nowe_zero, Flag.nowe_zero, ← r.over h k', ← r.over (h.map f) (k'.map f)]
    vfocus_sum; intro t
    rw [CutMap.cut_map,CutMap.cut_map]
    exact (l.cut (p.paid.cut t) (s.paid.cut t)).1
  have dg (F : q.Card i) (b' : F.box b) :
      a.dg F - z.G.res (-b)*a.vol = r.area (fun t => a.d (F.cut t)) :=
    a.dg_window b' r.le _ r.lo r.hi
  have hi :
      (X.nowe Y 0 - (f.map X).nowe (f.map Y) 0).val ≤ₐ[m.v]
      (-((a.dg X - z.G.res (-b)*a.vol) + (a.dg Y - z.G.res (-b)*a.vol)) / v).val := by
    rw [Flag.nowe_zero, Flag.nowe_zero, ← r.over h k', ← r.over (h.map f) (k'.map f),
      dg X h,dg Y k']
    vfocus_sum; intro t
    rw [CutMap.cut_map,CutMap.cut_map]
    exact (l.cut (p.paid.cut t) (s.paid.cut t)).2
  xrtrop +zetaDelta only [l.le,l.huge,l.bill_mod p,l.bill_mod s,lo,hi,
    k.body_volume_mod l.le l.regular,bm]

private theorem shift (p : q.Affordable m i X) (t) (tm : m.Mod t) :
    q.Affordable m i (X.shift t (by xtrop only [l.le,tm])) where
  fits := p.fits.shift tm
  paid := p.paid.shift (tm.mono l.le)
  energy := by
    rw [Setup.energy,Bundle.dg_shift]
    xrtrop only [l.le,l.regular,l.bill_mod p,k.body_volume_mod l.le l.regular,tm]

theorem nowe (p : q.Affordable m i X) (s : q.Affordable m i Y)
    (a : z.G.R) (ma : m.Mod a) :
    ((q.poolH i j).map X).nowe ((q.poolH i j).map Y) a =ₐ[z.G.res m.v] X.nowe Y a := by
  have h := l.match_zero (l.shift p a ma) s
  rw [CutMap.map_shift,Flag.nowe_shift,Flag.nowe_shift,zero_add,Scale.res_val] at h
  xrtrop only [l.le,h]

theorem nd (p : q.Affordable m i X) (s : q.Affordable m i Y) :
    ((q.poolH i j).map X).nd ((q.poolH i j).map Y) =ₐ[z.G.res m.v] X.nd Y := by
  have g : m ≤ z.G := by xtrop only [l.le]
  exact AlmostLE.antisymm
    (Flag.nd_le_approx g (p.fits.map _) (s.fits.map _)
      (fun t h _ => (l.nowe p s t h).le)
      (fun t h _ => (l.nowe s p t h).le))
    (Flag.nd_le_approx g p.fits s.fits
      (fun t h _ => (l.nowe p s t h).symm.le)
      (fun t h _ => (l.nowe s p t h).symm.le))

theorem square (p : q.Affordable m i X) (s : q.Affordable m i Y) :
    (((q.poolH i j).map X).nd ((q.poolH i j).map Y)).val ^ 2 =ₐ[m.v] (X.nd Y).val ^ 2 := by
  xrtrop only [l.le,l.nd p s,p.fits.nd s.fits]
end DeepLink

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
