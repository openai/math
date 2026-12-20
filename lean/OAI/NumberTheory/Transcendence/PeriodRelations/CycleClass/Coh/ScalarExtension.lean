module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.TraceTransfer
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Positivity

/-!
# Transfer the cycle theorem across extensions of coefficients
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k R S : Type} [Field k] [Field R] [Field S]
variable {X Y Z : SchFT k}
variable {H : Coh.{u} k R} {K : Coh.{v} k S} {σ : R →+* S}
variable {c : H.C1} {d : K.C1} {t : H.Trace} {u : K.Trace}

namespace Ext

variable (e : H.Ext K σ SP)
include e

lemma kunneth_iff (hx : SP X) (hy : SP Y) (hz : SP Z) (f : Z ⟶ X) (g : Z ⟶ Y) :
    Bijective (H.cross f g) ↔ Bijective (K.cross f g) := by
  have b : IsBC σ (TensorProduct.map (e.total hx) (e.total hy)) := by
    -- Universe polymorphic; cf PeriodRelations.Ogus.tensorBC for more general rings
    let v := Module.Free.chooseBasis R (H.Total X)
    let w := Module.Free.chooseBasis R (H.Total Y)
    refine IsBC.of_basis (v.tensorProduct w)
      (((e.isBC_total hx).basis v).tensorProduct ((e.isBC_total hy).basis w)) _ ?_
    rintro ⟨i,j⟩
    simp
  symm
  refine b.map_bijective_iff (e.isBC_total hz) fun z => ?_
  induction z with
  | add _ _ ih jh => simp only [map_add,ih,jh]
  | tmul =>
    rw [TensorProduct.map_tmul, cross_tmul, cross_tmul, total_mul,
      e.total_pull hz hx, e.total_pull hz hy]

lemma h0_iff (hx : SP X) :
    Bijective (fun a : R => a • H.one X) ↔ Bijective (fun a : S => a • K.one X) := by
  symm
  refine IsBC.map_bijective_iff (f := (IsBC.ringHom σ).linearMap)
    (a := LinearMap.toSpanSingleton R _ (H.one X))
    (b := LinearMap.toSpanSingleton S _ (K.one X))
    (IsBC.ringHom σ) (e.isBC hx _) ?_
  intro r
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smulₛₗ, e.one]; rfl

namespace WithC1

variable {e} (hc : e.WithC1 c d)
include hc

lemma ample_iff (hx : SP X) (r : ℕ) :
    (∃ L : X.X.Line, L.IsVeryAmple X.π ∧ H.cTotal c X L ^ r ≠ 0) ↔
    (∃ L : X.X.Line, L.IsVeryAmple X.π ∧ K.cTotal d X L ^ r ≠ 0) := by
  refine exists_congr fun L => and_congr Iff.rfl ?_
  rw [← map_ne_zero_iff (e.total hx) (e.isBC_total hx).field_injective,
    total_pow, cTotal, total_incl, hc, cTotal]

variable [CompareChern.{u,v}]

lemma emb (h : H.BundleFormula c SP) (hx : SP X) (i : Y ⟶ X) (r : ℕ) :
    e.total hx (H.emb c i r) = K.emb d i r := by
  rw [Coh.emb, Coh.emb, total_incl, hc.ch h]

lemma weak_iff : H.Weak c ↔ K.Weak d := by
  constructor
  · intro w
    exact {
      toBundleFormula := (pbf_iff hc).mp w.toBundleFormula
      kunneth hx hy f g sq :=
        (e.kunneth_iff hx hy (hx.of_prod hy f g sq) f g).mp (w.kunneth hx hy f g sq)
      h0 hx conn := (e.h0_iff hx).mp (w.h0 hx conn)
      ch_low hx x r hr := by rw [← hc.ch w.toBundleFormula hx, w.ch_low hx x r hr, map_zero]
      ample p := (hc.ample_iff p.sp _).mp (w.ample p)
      slide p x := by
        have h := p.sp.prod p.sp
        induction x using (e.isBC_total p.sp).induction with
        | add _ _ ih jh => simp only [map_add, add_mul, mul_add, ih, jh]
        | smul =>
          rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm,
            ← e.total_pull h p.sp, ← e.total_pull h p.sp, ← hc.emb w.toBundleFormula h,
            ← total_mul, ← total_mul, w.slide p]
    }
  · intro w
    have b := (pbf_iff hc).mpr w.toBundleFormula
    exact {
      toBundleFormula := b
      kunneth hx hy f g sq :=
        (e.kunneth_iff hx hy (hx.of_prod hy f g sq) f g).mpr (w.kunneth hx hy f g sq)
      h0 hx conn := (e.h0_iff hx).mpr (w.h0 hx conn)
      ch_low hx x r hr := (e.isBC hx _).field_injective (by
        rw [hc.ch b, w.ch_low hx x r hr, map_zero])
      ample p := (hc.ample_iff p.sp _).mpr (w.ample p)
      slide p x := (e.isBC_total (p.sp.prod p.sp)).field_injective (by
        rw [total_mul, total_mul, hc.emb b, e.total_pull _ p.sp,
          e.total_pull _ p.sp, w.slide p])
    }

variable [IsAlgClosed k] [Transverse] [CharZero R] [Cutting]
  [CycleIntersection] [ChernIdentities.{u}] [ChernIdentities.{v}]

lemma trace' (h : H.Tracing c t) (g : K.Tracing d u)
    (hx : SP X) (x : H.Total X) :
    u X (e.total hx x) = σ (t X x) := by
  refine h.compare (e.map hx) (e.maps hx) (e.isBC hx) g hx hx ?_ x
  intro x cl
  change u X (e.total hx _) = _
  rw [hc.prime h.toBundleFormula, (g.normTrace hx).point x cl]

lemma total_push' (h : H.TraceDuality c t) (g : K.TraceDuality d u)
    (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (x : H.Total X) :
    e.total hy (H.push t f x) = K.push u f (e.total hx x) := by
  -- As in total_push
  have tr := fun {X} => hc.trace' h.toTracing g.toTracing (X := X)
  apply g.ext_left hy
  intro y
  induction y using (e.isBC_total hy).induction with
  | add _ _ a b => simp only [mul_add, map_add, a, b]
  | smul =>
    simp only [mul_smul_comm, map_smul]
    rw [← total_mul, tr, h.trace_push_mul hy,
        g.trace_push_mul hy, ← e.total_pull hx hy, ← total_mul, tr]

lemma core_iff (h : H.TraceDuality c t) (g : K.TraceDuality d u) :
    H.Core c t ↔ K.Core d u := by
  constructor
  · intro r
    refine ⟨g, ?_⟩
    intro X Y hx hy f x
    rw [← hc.prime h.toBundleFormula hx, ← hc.total_push' h g hx hy,
      r.push_prime hx hy, map_nsmul, hc.prime h.toBundleFormula]
  · intro r
    refine ⟨h, ?_⟩
    intro X Y hx hy f x
    apply (e.isBC_total hy).field_injective
    rw [hc.total_push' h g hx hy, hc.prime h.toBundleFormula, r.push_prime hx hy,
      map_nsmul, hc.prime h.toBundleFormula]

lemma strong_iff [CharZero S] [TraceThm.{u}] [TraceThm.{v}] [ProjectiveBundles] :
    (∃ t, H.Strong c t) ↔ (∃ u, K.Strong d u) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨u,g⟩ := (hc.weak_iff.mp h.weak).traceDuality
    exact ⟨u, ((hc.core_iff h.core.toTraceDuality g).mp h.core).strong⟩
  · rintro ⟨u,g⟩
    obtain ⟨t,h⟩ := (hc.weak_iff.mpr g.weak).traceDuality
    exact ⟨t, ((hc.core_iff h g.core.toTraceDuality).mpr g.core).strong⟩

end WithC1
end Ext
end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v

theorem ScalarThm.assemblyStep [CompareChern.{u,v}] [Transverse] [Cutting]
    [CycleIntersection] [ChernIdentities.{u}] [ChernIdentities.{v}]
    [TraceThm.{u}] [TraceThm.{v}] [ProjectiveBundles] : ScalarThm.{u,v} where
  strong hc := hc.strong_iff
  trace hc _ _ h g := hc.trace' h.core.toTracing g.core.toTracing

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
