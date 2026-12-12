module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiParabolic
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange

/-!
# Extending actions under flat base change
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open scoped TensorProduct
namespace Pat.Par

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {K : Subgroup GLAd}

/-- Independence of coefficients detects zero relations. -/
lemma detect {ι : Type*} [Fintype ι] {c : ι → S} (hc : LinearIndependent R c)
    (x : ι → Par K R) (hx : ∑ i, c i • map (algebraMap R S) (x i) = 0)
    (i : ι) : x i = 0 := by
  ext j
  exact Fintype.linearIndependent_iff.mp hc (fun i => (x i).val j) (by
    have he := congrFun (congrArg Subtype.val hx) j
    rw [Submodule.coe_sum, Finset.sum_apply] at he
    exact Eq.trans (Finset.sum_congr rfl fun i _ => (Algebra.smul_def ..).trans (mul_comm ..)) he) i

theorem isBC [IsNoetherianRing R] [Module.Flat R S] (h : IsOpen (K : Set GLAd)) :
    IsBC (algebraMap R S) (map (K := K) (algebraMap R S)) :=
  .of_equiv (tensorIso _ _ _ h) fun _ => (tensorIso_tmul ..).trans (one_smul ..)

end Pat.Par
end OAI.NumberTheory.Transcendence.Modularity

namespace OAI.NumberTheory.Transcendence.IsBC

variable {G R S : Type*} [Monoid G] [CommSemiring R] [CommSemiring S]
variable {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
variable {σ : R →+* S} {f : M → N}

/-- Extension of representations. -/
def extendRep (h : IsBC σ f) (α : Representation R G M) : Representation S G N where
  toFun g := h.lift (h.linearMap.comp (α g))
  map_one' := h.ext fun x => by simp
  map_mul' g g' := h.ext fun x => by simp

lemma extendRep_apply (h : IsBC σ f) (α : Representation R G M) (g x) :
    h.extendRep α g (f x) = f (α g x) :=
  h.lift_apply (h.linearMap.comp (α g)) x

end OAI.NumberTheory.Transcendence.IsBC

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Par

variable {G : Type*} [Monoid G]
variable {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable [IsNoetherianRing R] [Module.Flat R S]
variable {K L : Subgroup GLAd}
variable (hK : IsOpen (K : Set GLAd)) (hL : IsOpen (L : Set GLAd))
variable (α : Representation R G (Par K R)) (β : Representation R G (Par L R))

def actBC (hK : IsOpen (K : Set GLAd)) (α : Representation R G (Par K R)) :
    Representation S G (Par K S) :=
  (isBC hK).extendRep α

lemma actBC_apply (a x) :
    actBC S hK α a (map (algebraMap R S) x) =
      map (algebraMap R S) (α a x) :=
  (isBC hK).extendRep_apply α a x

lemma actBC_pull (g : GLAd) (hg : ∀ k ∈ L, g⁻¹ * k * g ∈ K) (a)
    (h : ∀ x, β a (pull _ hg x) = pull _ hg (α a x)) (x) :
    actBC S hL β a (pull _ hg x) = pull _ hg (actBC S hK α a x) := by
  suffices (actBC S hL β a).comp (pull _ hg) = (pull _ hg).comp (actBC S hK α a) from
    LinearMap.congr_fun this x
  refine (isBC (R := R) hK).ext fun y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_pull, actBC_apply, actBC_apply, h, map_pull]

lemma actBC_map {T : Type} [CommRing T] (i : S →+* T) {a : G}
    {b : Module.End T (Par K T)}
    (h : ∀ y,
      b (map i (map (algebraMap R S) y)) = map i (map (algebraMap R S) (α a y))) (x) :
    b (map i x) = map i (actBC S hK α a x) := by
  suffices b.comp (map i) = (map i).comp (actBC S hK α a) from
    LinearMap.congr_fun this x
  exact (isBC (R := R) hK).ext fun y => by simp only [LinearMap.comp_apply, h, actBC_apply]


end OAI.NumberTheory.Transcendence.Modularity.Pat.Par
