module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.TraceAxioms

/-!
# Total classes supported on one piece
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

variable {ι : Type} {U : ι → SchFT k} {f : ∀ i, U i ⟶ X} {i : ι}

/-- A class supported on one piece. -/
structure Single (f : ∀ i, U i ⟶ X) (i : ι) (x : H.Total X) (y : H.Total (U i)) : Prop where
  at_i : H.pullTotal (f i) x = y
  off (j : ι) (hj : j ≠ i) : H.pullTotal (f j) x = 0

namespace Single

variable {x x' : H.Total X} {y y' : H.Total (U i)}

lemma zero (f : ∀ i, U i ⟶ X) (i : ι) : Single f i (0 : H.Total X) 0 :=
  ⟨map_zero _, fun _ _ => map_zero _⟩

lemma add (s : Single f i x y) (s' : Single f i x' y') :
    Single f i (x+x') (y+y') where
  at_i := by rw [map_add, s.at_i, s'.at_i]
  off j hj := by rw [map_add, s.off j hj, s'.off j hj, add_zero]

lemma smul (s : Single f i x y) (a : E) : Single f i (a • x) (a • y) where
  at_i := by rw [map_smul, s.at_i]
  off j hj := by rw [map_smul, s.off j hj, smul_zero]

lemma sum [Fintype ι] (s : Single f i x y)
    {A : Type*} [AddCommMonoid A] [Module E A] (g : ∀ j, H.Total (U j) →ₗ[E] A) :
    ∑ j, g j (H.pullTotal (f j) x) = g i y := by
  rw [Fintype.sum_eq_single i, s.at_i]
  intro j hj; rw [s.off j hj, map_zero]

end Single

namespace BundleFormula

section

variable (g : H.BundleFormula c SP) (hx : SP X)
    (f : ∀ i, U i ⟶ X) (hf : Partition (fun i => (f i).hom))
include g hx hf

variable {x x' : H.Total X} {y : H.Total (U i)}

lemma single_mul (s : Single f i x y) (a) :
    Single f i (a*x) (H.pullTotal (f i) a * y) where
  at_i := by rw [g.pullTotal_mul (hx.piece f hf i) hx, s.at_i]
  off j hj := by rw [g.pullTotal_mul (hx.piece f hf j) hx, s.off j hj, mul_zero]

lemma single_right (s : Single f i x y) (a) :
    Single f i (x*a) (y * H.pullTotal (f i) a) where
  at_i := by rw [g.pullTotal_mul (hx.piece f hf i) hx, s.at_i]
  off j hj := by rw [g.pullTotal_mul (hx.piece f hf j) hx, s.off j hj, zero_mul]

lemma single_prime [ChernIdentities.{u}] [CycleIntersection] (i : ι) (z : (U i).X) :
    Single f i (H.prime c X ((f i).hom z)) (H.prime c (U i) z) := by
  have := hf.isOpenImmersion
  exact ⟨g.prime_open (hx.piece f hf i) hx _ _,
    fun j hj => g.prime_zero (hx.piece f hf j) hx _ (hf.disj i z hj)⟩

variable [Finite ι]

lemma piece_ext (h : ∀ i, H.pullTotal (f i) x = H.pullTotal (f i) x') :
    x = x' :=
  Total.ext fun n =>
    (g.partition hx (hx.piece f hf) f hf n).1 (funext fun i => by
      simpa using congrArg (H.proj (U i) n) (h i))

lemma single_unique (s : Single f i x y) (s' : Single f i x' y) :
    x = x' := by
  apply g.piece_ext hx f hf
  intro j
  obtain rfl | hj := eq_or_ne j i
  · rw [s.at_i, s'.at_i]
  · rw [s.off j hj, s'.off j hj]

lemma single_exists_deg (i : ι) {n : ℤ} {y : H.Total (U i)} (dy : Deg n y) :
    ∃ x, Single f i x y ∧ Deg n x := by
  classical
  obtain ⟨y,rfl⟩ := dy
  obtain ⟨x,e⟩ := (g.partition hx (hx.piece f hf) f hf n).2 (Pi.single i y)
  have k (j : ι) : H.pull (f j) n x = _ := congrFun e j
  refine ⟨H.incl X _ x, ⟨?_,?_⟩, deg_incl _⟩
  · rw [pullTotal_incl, k, Pi.single_eq_same]
  · intro j hj; rw [pullTotal_incl, k, Pi.single_eq_of_ne hj, map_zero]

lemma single_exists (i : ι) (y : H.Total (U i)) : ∃ x, Single f i x y := by
  induction y using Total.induction with
  | zero => exact ⟨0,.zero ..⟩
  | add _ _ ih jh =>
    obtain ⟨_,a⟩ := ih; obtain ⟨_,b⟩ := jh
    exact ⟨_,a.add b⟩
  | incl n y =>
    obtain ⟨x,s,-⟩ := g.single_exists_deg hx f hf i (deg_incl y)
    exact ⟨x,s⟩

lemma single_deg (s : Single f i x y) {n} (dy : Deg n y) : Deg n x := by
  obtain ⟨x',s',dx⟩ := g.single_exists_deg hx f hf i dy
  rwa [g.single_unique hx f hf s s']

end

lemma single_sum [Fintype ι] (g : H.BundleFormula c SP) (hx : SP X)
    (f : ∀ i, U i ⟶ X) (hf : Partition (fun i => (f i).hom))
    (x : H.Total X) {z : ι → H.Total X}
    (h : ∀ i, Single f i (z i) (H.pullTotal (f i) x)) :
    ∑ i, z i = x := by
  refine g.piece_ext hx f hf fun i => ?_
  rw [map_sum, Fintype.sum_eq_single i, (h i).at_i]
  exact fun j hj => (h j).off i (Ne.symm hj)

end BundleFormula

namespace Tracing

lemma single_trace [Fintype ι] (s : H.Tracing c t) (hx : SP X)
    (f : ∀ i, U i ⟶ X) (hf : Partition (fun i => (f i).hom))
    {x : H.Total X} {y : H.Total (U i)} (r : Single f i x y) :
    t X x = t (U i) y := by
  rw [s.trace_partition hx f hf, r.sum (fun i => t (U i))]

end Tracing

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
