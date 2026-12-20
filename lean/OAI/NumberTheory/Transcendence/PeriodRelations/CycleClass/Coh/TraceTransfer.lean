module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Trace
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ScalarExtension

/-!
# Transfer normalized traces across cohomology isomorphisms
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k k' R S : Type} [Field k] [Field k'] [Field R] [Field S]
variable {X : SchFT k} {Y : SchFT k'}
variable {H : Coh.{u} k R} {K : Coh.{v} k' S} {σ : R →+* S}
variable {c : H.C1} {d : K.C1} {t : H.Trace} {u : K.Trace}

variable (f : ∀ i, H.g X i →ₛₗ[σ] K.g Y i)

lemma Deg.mapTotalₛₗ {i} {x : H.Total X} (h : Deg i x) :
    Deg i (mapTotalₛₗ f x) := by
  obtain ⟨x,rfl⟩ := h
  rw [mapTotalₛₗ_incl]
  exact deg_incl _

variable (m : Maps (fun i => (f i).toAddMonoidHom))
include m

lemma Maps.mapTotalₛₗ_mul (x y : H.Total X) :
    mapTotalₛₗ f (x*y) = mapTotalₛₗ f x * mapTotalₛₗ f y :=
  m.mapTotal_mul ..

variable (b : ∀ i, IsBC σ (f i))
include b

lemma Lower.map {x : H.Total X} (h : Lower x) :
    Lower (mapTotalₛₗ f x) := by
  obtain ⟨i,j,hij,hx,y,hy,ny,h⟩ := h
  refine ⟨i,j,hij,hx.mapTotalₛₗ f,_,hy.mapTotalₛₗ f,
    (map_ne_zero_iff _ (isBC_mapTotalₛₗ f b).field_injective).mpr ny,?_⟩
  rintro _ ⟨a,rfl⟩
  induction a using (b 0).induction with
  | add _ _ ih jh =>
    obtain ⟨s,e,e'⟩ := ih
    obtain ⟨z,g,g'⟩ := jh
    exact ⟨s+z, by rw [map_add,add_mul,add_smul,e,g],
      by rw [map_add,add_mul,add_smul,e',g']⟩
  | smul s a =>
    obtain ⟨r,e,g⟩ := h _ (deg_incl a)
    rw [map_smul, ← mapTotalₛₗ_incl, smul_mul_assoc, smul_mul_assoc,
      ← m.mapTotalₛₗ_mul, ← m.mapTotalₛₗ_mul, e,g,map_smulₛₗ,map_smulₛₗ]
    exact ⟨s * σ r, (mul_smul ..).symm, (mul_smul ..).symm⟩

variable [IsAlgClosed k] [IsAlgClosed k'] [CharZero R] [Transverse]
  [ChernIdentities.{u}] [ChernIdentities.{v}] [CycleIntersection] [Cutting]

/-- Suffices to compare on closed point classes. -/
lemma Tracing.compare (h : H.Tracing c t) (g : K.Tracing d u)
    (hx : SP X) (hy : SP Y)
    (pt : ∀ x : X.X, ClosedPt x → u Y (mapTotalₛₗ f (H.prime c X x)) = 1)
    (x : H.Total X) :
    u Y (mapTotalₛₗ f x) = σ (t X x) := by
  induction x using h.trace_induction hx with
  | zero => simp
  | add _ _ ih jh => simp only [map_add,ih,jh]
  | lower x lo =>
    rw [(g.normTrace hy).lower (lo.map f m b), (h.normTrace hx).lower lo, map_zero]
  | point x cl r =>
    rw [map_smulₛₗ, map_smul, map_smul, pt x cl, (h.normTrace hx).point x cl]
    simp

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
