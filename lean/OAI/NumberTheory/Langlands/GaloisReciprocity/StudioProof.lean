module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ride
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Film
public import OAI.NumberTheory.Langlands.Fit
import OAI.NumberTheory.Langlands.GaloisReciprocity.SplitPair
import OAI.NumberTheory.Langlands.WeavePP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Neutral.ArrayNeutral

/-!
# From tape rides to studio operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Blend Filter
open scoped Topology

variable {I : Type} {L : ℝ} {t : Terrain} {σ : Roster}
  {f : Fixture L} {v : I → Venue f} {v' : Venue f}


private lemma refined [FitKit] {x : Film v' σ t} (h : x.Hot)
    {a} (y : σ.V a) : (x.g.glyph y).Refined := by
  have hy := h.pure y
  have ht := FitKit.array v'.B x.T x.valid a
  exact ⟨hy, fun q B _ _ e => by
    rw [← hy.stable q trivial trivial e]
    exact (ht.radG_iso q B e).monic.pull_push _, hy.splice_eq ht⟩

namespace Ride

variable (x : ∀ i, Film (v i) σ t) (r : Ride (fun i => (x i).T) v'.B.P)

/-- Consequences of washing films. -/
private structure Output (y : Film v' σ t) : Prop where
  hot : y.Hot
  record : {p | ∀ᶠ i in r.M.mix.support, p ∈ (x i).Record} ⊆ y.Record
  mass : y.mass = r.tape.mult
  profile (e B d) (hd : 0 < d) :
    r.M.mix.has
      (fun i => (x i).profile e (r.M.lens.frame B) (r.M.lens.time d) *
        ((x i).mass * r.M.lens.b))
      (y.profile e B d * y.mass)

private lemma cancelMix {m : Mix I} {f : I → ℝ} {y c : ℝ} (hc : 0 < c)
    (h : m.has (fun i => f i * c) (y*c)) : m.has f y := by
  simpa only [mul_inv_cancel_right₀ hc.ne'] using h.mul c⁻¹

private theorem output (hL : t.L ≤ L) {K : ℝ}
    (hK : ∀ᶠ i in r.M.mix.support, (x i).mass ≤ K)
    (hc : Colorfast r.M (fun i => (x i).g)) :
    ∃ y, Output x r y := by
  have hw : SameWeight r.M := fun p =>
    Eventually.of_forall fun i => ((x i).valid.places.weight trivial).trans
      (r.valid.places.weight (p := p) trivial).symm
  have hk : ∀ᶠ i in r.M.mix.support, (x i).T.mult ∈ Set.Icc 0 K :=
    hK.mono (fun i hi => ⟨(x i).pos.le, hi⟩)
  obtain ⟨g,hg⟩ := Wash.exists_wash hL r.good r.spins r.route hk hc
  let y : Film v' σ t := ⟨_,g,r.valid⟩
  refine ⟨y, hg.warm r.good hk (fun a _ h => (r.valid.neutral h).array a) hc,
    fun _ => hg.record r.good hw hk, rfl, ?_⟩
  intro e B d hd
  have he := r.good.toExact
  have ht : 0 < r.M.lens.time d := by rw [Lens.time_eq]; exact mul_pos r.M.lens.kpos hd
  have eb : (r.M.lens.frame B).val.mass = r.M.lens.b * B.val.mass :=
    (r.M.lens.mass B.val).trans (r.M.lens.width_eq _)
  cases e with
  | gen e =>
    have h0 := he.rank (hg.gen he B 0 e)
    rw [Lens.width_zero] at h0
    apply cancelMix B.val.mass_pos
    rw [mul_assoc, ← y.rank]
    refine h0.congr' (fun i => ?_)
    rw [(x i).rank _ _ (r.M.lens.time d), eb, mul_assoc, mul_assoc]
  | joint p e =>
    have h0 :
        r.M.mix.has (fun i =>
          ((v i).B.P.place p).len
            ((x i).g.joint (r.M.lens.frame B) (r.M.lens.width 0) p
              (r.M.lens.time 0) (r.M.lens.time d) e).obj)
          ((v'.B.P.place p).len (g.joint B 0 p 0 d e).obj * r.M.lens.k) := by
      rw [← hg.joint he B 0 p hd.le e]
      exact hw.len he _ hd.le _ _
    rw [Lens.width_zero, Lens.time_zero] at h0
    apply cancelMix (mul_pos ht B.val.mass_pos)
    have ey : y.profile (.joint p e) B d * y.mass * (r.M.lens.time d * B.val.mass)
        = (v'.B.P.place p).len (y.g.joint B 0 p 0 d e).obj * r.M.lens.k := by
      rw [y.len B p e hd, Lens.time_eq]; ring
    rw [ey]
    refine h0.congr' (fun i => ?_)
    rw [(x i).len _ _ _ ht, eb]; ring

variable [FitKit]

private theorem finite_output [Finite I] (hL : t.L ≤ L) (h : ∀ i, (x i).Hot) :
    ∃ y, Output x r y := by
  obtain ⟨k,hk⟩ := (Set.finite_range fun i => (x i).mass).bddAbove
  exact output x r hL (Eventually.of_forall fun i => hk ⟨i,rfl⟩)
    (Colorfast.finite _ (fun i _ y => refined (h i) y)
      (fun i => (x i).pos.le) h)

private theorem unary {v : Venue f} (x : Film v σ t) (hL : t.L ≤ L) (hx : x.Hot)
    {r : Ride.Solo x.T v'.B.P} {z} (s : Ride.Single r z) :
    ∃ y : Film v' σ t, y.Hot ∧ x.Record ⊆ y.Record ∧ y.mass = r.tape.mult ∧
      ∀ e B d, 0 < d → y.profile e B d = x.profile e (z.frame B) (z.time d) := by
  obtain ⟨y,h⟩ := finite_output (fun _ => x) r hL (fun _ => hx)
  refine ⟨y,h.hot,fun _ hp => h.record (Eventually.of_forall fun _ => hp), h.mass,
    fun e B d hd => ?_⟩
  apply mul_right_cancel₀ y.pos.ne'
  rw [← s.lens]
  refine (h.profile e B d hd).unique ?_
  rw [h.mass]
  exact r.route.mult.mul' _

end Ride

variable [FitKit] [RideAPI]

private theorem normalized {v : Venue f} (x : Film v σ t) (hL : t.L ≤ L)
    (hx : x.Hot) {a} (ha : 0 < a) :
    ∃ y : Film v σ t, y.Hot ∧ x.Record ⊆ y.Record ∧ y.mass = a ∧
      ∀ e B d, 0 < d → y.profile e B d = x.profile e B d := by
  obtain ⟨r,s,hr⟩ := RideAPI.amplify v.B x.T x.valid ha
  obtain ⟨y,hy,yx,h1,h⟩ := Ride.unary x hL hx (v' := v) s
  exact ⟨y,hy,yx,h1.trans hr,h⟩

theorem Studio.proof (hL : t.L ≤ L) : Studio f t where
  amplify x hx _ ha := normalized x hL hx ha
  slide {v _} x hx u := by
    obtain ⟨r,s⟩ := RideAPI.travel v.B x.T x.valid u
    obtain ⟨y,hy,yx,_,h⟩ := Ride.unary x hL hx (v' := v) s
    exact ⟨y,hy,yx,h⟩
  pair {v σ} x y hx hy := by
    let u : Bool → Film v σ t := fun b => if b then y else x
    obtain ⟨r,s⟩ := RideAPI.pair v.B (fun i => (u i).T) (fun i => (u i).valid)
    obtain ⟨z,h⟩ := Ride.finite_output u (v' := v) r hL
      (fun b => by cases b; exact hx; exact hy)
    refine ⟨z,h.hot,fun a ⟨px,py⟩ => h.record (Eventually.of_forall (fun b => by
      cases b; exact px; exact py)), h.mass.trans ?_, ?_⟩
    · have e := s.value r.route.mult
      simpa only [s.lens, Lens.id, mul_one] using! e
    · intro e B d hd
      have he := s.value (h.profile e B d hd)
      simpa only [s.lens, Lens.id, mul_one] using! he
  shrink v {k} hk := by
    obtain ⟨w,h⟩ := RideAPI.contract v ⟨k,hk⟩
    refine ⟨w, fun x hx => ?_⟩
    obtain ⟨r,s⟩ := h x.T x.valid
    obtain ⟨y,hy,yx,_,p⟩ := Ride.unary x hL hx (v' := w) s
    exact ⟨y,hy,yx,p⟩
  limit {I} U _ v := by
    obtain ⟨w,h⟩ := RideAPI.limit U v
    refine ⟨w, ?_⟩
    intro σ x hx hb
    have ex (i) : ∃ y : Film (v i) σ t, y.mass = 1 ∧ ((x i).Hot →
        y.Hot ∧ (x i).Record ⊆ y.Record ∧
          ∀ e B d, 0 < d → y.profile e B d = (x i).profile e B d) := by
      by_cases hi : (x i).Hot
      · obtain ⟨y,h₁,h₂,h₃,h₄⟩ := normalized _ hL hi one_pos
        exact ⟨y,h₃,fun _ => ⟨h₁,h₂,h₄⟩⟩
      · obtain ⟨y,hy⟩ := Film.blank (v i) σ t
        exact ⟨y,hy,fun hh => (hi hh).elim⟩
    choose y hy hxy using ex
    obtain ⟨r,l⟩ := h (fun i => (y i).T) (fun i => (y i).valid) hy
    have transfer {p} (hp : ∀ᶠ i in U.f, p ∈ (x i).Record) :
        ∀ᶠ i in r.M.mix.support, p ∈ (y i).Record := by
      rw [l.support]
      exact (hp.and hx).mono fun i ⟨hi,ht⟩ => (hxy i ht).2.1 hi
    have ht : ∀ᶠ i in r.M.mix.support, (y i).Hot := by
      rw [l.support]; exact hx.mono fun i hi => (hxy i hi).1
    have hc : Colorfast r.M (fun i => (y i).g) := by
      refine Colorfast.of_warm r.M (fun p => ht.mono fun _ h => refined h p) ?_ ht
      intro _ p ε hε
      obtain ⟨c,hc⟩ := hb p ε hε
      exact ⟨c,transfer hc⟩
    obtain ⟨z,hz⟩ := Ride.output y (v' := w) r hL (Eventually.of_forall fun i => (hy i).le) hc
    refine ⟨z,hz.hot,fun _ hp => hz.record (transfer hp), ?_⟩
    have hm : z.mass = 1 := by
      have he := l.value r.route.mult
      change Tendsto (fun i => (y i).mass * _) _ _ at he
      simp_rw [hy,l.lens,Lens.id,mul_one] at he
      exact hz.mass.trans (tendsto_nhds_unique he tendsto_const_nhds)
    intro e B d hd
    have he := l.value (hz.profile e B d hd)
    simp_rw [hy,hm,l.lens,Lens.id,mul_one] at he
    exact he.congr' (hx.mono fun i hi => (hxy i hi).2.2 e B d hd)

end OAI.NumberTheory.Langlands.GaloisReciprocity
