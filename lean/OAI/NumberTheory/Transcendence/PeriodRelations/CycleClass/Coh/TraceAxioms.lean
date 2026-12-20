module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Degree
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ClosedImmersion
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Restriction
public import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank

import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity

/-!
# Intermediate lemmas for the cycle theorem

* `Weak`: Künneth, H⁰, ch in low degree, nonvanishing of a top
  power and "slide" for diagonals. We will show this already
  gives normalized duality.
* `TraceDuality`: additionally normalized duality.
* `Core`: additionally push formula. Will be equivalent to `Strong`.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

section

variable (H c)

/-- Class from a closed immersion, as ch in a prescribed degree. -/
def emb (i : Y ⟶ X) (r : ℕ) : H.Total X :=
  H.incl X _ (H.ch c X r (K0.closed i.hom.ker))

lemma deg_emb (i : Y ⟶ X) (r : ℕ) : Deg (2*r) (H.emb c i r) :=
  deg_incl _

structure Weak : Prop extends H.BundleFormula c SP where
  kunneth {X Y Z : SchFT k} (hx : SP X) (hy : SP Y)
      (f : Z ⟶ X) (g : Z ⟶ Y) (sq : IsPullback f.hom g.hom X.π Y.π) :
    Bijective (H.cross f g)
  h0 {X : SchFT k} (hx : SP X) (conn : ConnectedSpace X.X) :
    Bijective (fun a : E => a • H.one X)
  ch_low {X : SchFT k} (hx : SP X) (x : X.X) (r : ℕ) (hr : r < cod X x) :
    H.ch c X r (K0.prime x) = 0
  ample {X : SchFT k} {d} (p : PC X d) :
    ∃ L : X.X.Line, L.IsVeryAmple X.π ∧ H.cTotal c X L ^ d ≠ 0
  slide {X : SchFT k} {d} (p : PC X d) (x : H.Total X) :
    H.pullTotal (fst X X) x * H.emb c (dbl X) d =
      H.emb c (dbl X) d * H.pullTotal (snd X X) x

structure Tracing (t : H.Trace) : Prop extends H.Weak c where
  trace_prime {X : SchFT k} (hx : SP X) (x : X.X) (closed : IsClosed ({x} : Set X.X)) :
    t X (H.prime c X x) = 1
  trace_partition {X : SchFT k} (hx : SP X) {ι : Type} [Fintype ι] {U : ι → SchFT k}
      (f : ∀ i, U i ⟶ X) (hf : Partition (fun i => (f i).hom)) (x : H.Total X) :
    t X x = ∑ i, t (U i) (H.pullTotal (f i) x)
  trace_off {X : SchFT k} (hx : SP X) {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
      {i : ℤ} (hi : i ≠ 2*d) (x : H.g X i) :
    t X (H.incl X _ x) = 0

structure TraceDuality (t : H.Trace) : Prop extends H.Tracing c t, H.Duality t

structure Core (t : H.Trace) : Prop extends H.TraceDuality c t where
  push_prime {X Y : SchFT k} (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (x : X.X) :
    H.push t f (H.prime c X x) =
      f.hom.residueDegree x • H.prime c Y (f.hom x)

end

/-- Closed immersion from a connected scheme gives exactly a prime. -/
lemma emb_prime {r} (dx : SmoothOfRelativeDimension (d+r) X.π)
    (p : PC Y d) (i : Y ⟶ X) [IsClosedImmersion i.hom] {y : Y.X} (g : GenPt y) :
    H.emb c i r = H.prime c X (i.hom y) := by
  have := p.sp.reduced
  have hy : IsMax y := fun z _ => g.le z
  rw [H.prime_eq_ch c _ _ (coheight_emb dx p.dim i hy), K0.prime, point_ker _ g]; rfl

/-! ## Oriented input -/

lemma Total.sum (x : H.Total X) :
    ∃ s : Finset ℤ, ∑ i ∈ s, H.incl X i (H.proj X i x) = x := by
  classical
  exact ⟨_, DirectSum.sum_support_of _⟩

namespace Oriented

variable (o : H.Oriented c)
include o

lemma pbf_sp : H.BundleFormula c SP := o.toBundleFormula.mono (fun _ => SP.sqp)

/-- Support annihilation in total cohomology. -/
lemma ann {U : SchFT k} (hx : SQP X) (hz : SQP Z)
    (i : Z ⟶ X) (j : U ⟶ X)
    (hi : IsClosedImmersion i.hom) (hj : IsOpenImmersion j.hom)
    (hr : Set.range j.hom = (Set.range i.hom)ᶜ)
    (a b : H.Total X) (ha : H.pullTotal i a = 0) (hb : H.pullTotal j b = 0) :
    a * b = 0 := by
  obtain ⟨_,ea⟩ := a.sum
  obtain ⟨_,eb⟩ := b.sum
  rw [← ea, ← eb, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  rw [← H.incl_cup X rfl, o.annihilate hx hz i j hi hj hr, map_zero]
  · rw [← proj_pullTotal, ha, map_zero]
  · rw [← proj_pullTotal, hb, map_zero]

variable [CycleIntersection] [ChernIdentities.{u}]

/-- Support of a closed immersion class. -/
lemma support_emb (hx : SP X) (hy : SQP Y) (i : Z ⟶ X) [IsClosedImmersion i.hom]
    (j : Y ⟶ X) [IsOpenImmersion j.hom]
    (hr : Set.range j.hom = (Set.range i.hom)ᶜ) (d : ℕ) :
    H.pullTotal j (H.emb c i d) = 0 := by
  have e : i.hom.ker.comap j.hom = ⊤ := by
    open Scheme.IdealSheafData in
      rw [← support_eq_bot_iff, support_comap]
    refine bot_unique fun y hy => ?_
    have h := Set.mem_range_self (f := j.hom) y
    rw [hr] at h
    exact False.elim (h ((i.hom.mem_support_ker _).mp hy))
  rw [emb, pullTotal_incl, o.splitting'.power.pull_ch hy hx.sqp,
    hx.prime.pull_flat hy.prime.regular j.hom inferInstance, e, K0.closed_top, map_zero, map_zero]

lemma weak : H.Weak c where
  toBundleFormula := o.pbf_sp
  kunneth hx hy := o.kunneth hx hy.sqp
  h0 := o.h0
  ch_low hx x r hr := by
    obtain ⟨_,j,hy,hj,e⟩ := open_compl hx.sqp (closure {x}) isClosed_closure
    apply (o.purity hx x j hj e).1 _ (by omega)
    rw [o.splitting'.power.pull_ch hy hx.sqp, K0.pull_prime_zero hy hx.sqp, map_zero, map_zero]
    rw [e]; exact fun h => h (subset_closure rfl)
  ample p := o.ample p.sp p.conn p.dim
  slide {X d} p x := by
    have hi := dbl_closed X
    have h := p.sp.prod p.sp
    obtain ⟨_,j,hy,hj,e⟩ := open_compl h.sqp _
      (dbl X).hom.isClosedEmbedding.isClosed_range
    rw [(H.deg_emb c (dbl X) d).comm (by simp) (H.pullTotal (snd X X) x),
      ← sub_eq_zero, ← sub_mul]
    refine o.ann h.sqp p.sp.sqp _ _ hi hj e _ _ ?_ (o.support_emb h hy _ _ e d)
    rw [map_sub, o.pullTotal_pull p.sp.sqp h.sqp p.sp.sqp,
      o.pullTotal_pull p.sp.sqp h.sqp p.sp.sqp]
    simp [dbl]

end Oriented

/-! ## Strong input -/

namespace Strong

variable [CharZero E] (h : H.Strong c t)
include h

lemma weak : H.Weak c where
  toBundleFormula := h.toBundleFormula
  kunneth := h.kunneth
  h0 := h.h0
  ch_low := h.ch_low
  ample {X d} p := by
    have := p.sp.2
    obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple X.π
    obtain ⟨n,hn,en⟩ := h.hyper_pow p.sp p.conn p.dim L hL
    refine ⟨L,hL,fun e => ?_⟩
    rw [e, map_zero] at en
    exact (show (n : E) ≠ 0 by exact_mod_cast hn.ne') en.symm
  slide {X d} p x := by
    have hi := dbl_closed X
    have hy := p.sp.prod p.sp
    obtain ⟨y,g⟩ := p.generic
    rw [← (H.deg_emb c (dbl X) d).comm (by simp),
      emb_prime (dim_prod p.dim p.dim) p (dbl X) g]
    have e := h.push_prime p.sp hy (dbl X) y
    rw [(dbl X).hom.residueDegree_of_preimmersion, one_smul] at e
    rw [← e, ← h.push_pull h.toLaw p.sp hy, ← h.push_pull h.toLaw p.sp hy,
      h.pullTotal_pull p.sp hy p.sp, h.pullTotal_pull p.sp hy p.sp]
    simp [dbl]

lemma core : H.Core c t where
  toWeak := h.weak
  trace_prime := h.trace_prime
  __ := h.toDuality
  push_prime := h.push_prime

end Strong

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
