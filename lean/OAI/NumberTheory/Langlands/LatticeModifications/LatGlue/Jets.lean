module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.Cover.Sections
public import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis
public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring

/-!
# Gluing linear maps on projective jet modules

Unlike patching modules, this simply uses the sheaf property for
sections. We supply criteria suitable for semilinear restriction maps
with the base change property, to minimize coherence conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] {l : ℕ∞}
variable {A B C : CommAlgCat.{0} k}

local notation "J" A:max => JetRing p l A

abbrev jmap (f : A ⟶ B) : J A →+* J B := JetRing.map f.hom.toRingHom

lemma jmap_comp (f : A ⟶ B) (g : B ⟶ C) (x : J A) :
    jmap g (jmap f x) = jmap (f ≫ g) x :=
  DFunLike.congr_fun (JetRing.map_comp ..).symm x

namespace Cover

variable {ι : Type} {s : ι → A}

lemma jet_ext [ZeroCast k p] [PerfectRing A p]
    (hs : Cover s) {x y : J A}
    (h : ∀ i, jmap (toAway (s i)) x = jmap (toAway (s i)) y) : x = y := by
  have e : x.out = y.out := by
    apply Ghost.witt_injective p A
    apply hs.ext (X := Ghost.space p k)
    intro i
    change Ghost.map _ _ = Ghost.map _ _
    rw [Ghost.map_witt, Ghost.map_witt, ← JetRing.out_map, ← JetRing.out_map]
    exact congrArg (fun z ↦ algebraMap _ (Ghost p (AwayAlg (s i))) z.out) (h i)
  simpa only [JetRing.of_out] using congrArg (JetRing.of (l := l)) e

lemma jet_glue [ZeroCast k p] [PerfectRing k p] [PerfectRing A p]
    (hs : Cover s) (x : ∀ i, J (AwayAlg (s i)))
    (h : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j) (hi hj),
      jmap (liftAway _ f hi) (x i) = jmap (liftAway _ f hj) (x j)) :
    ∃ y : J A, ∀ i, jmap (toAway (s i)) y = x i := by
  choose a ha using fun n hn ↦ hs.scalar p (fun i ↦ (x i).coeff n hn) (by
    intro B _ f i j hi hj
    simpa only [jmap, JetRing.coeff_map] using!
      congrArg (fun z ↦ z.coeff n hn) (h f i j hi hj))
  refine ⟨JetRing.mk p a, fun i ↦ ?_⟩
  ext n hn
  rw [jmap, JetRing.coeff_map, JetRing.coeff_mk]
  exact ha n hn i

local notation "O" i:max => AwayAlg (s i)
local notation "jm" => jmap (p := p) (l := l)

variable {M : Type} [AddCommGroup M] [Module (JetRing p l A) M]
  {Mi : ι → Type} [∀ i, AddCommGroup (Mi i)]
  [∀ i, Module (JetRing p l (AwayAlg (s i))) (Mi i)]

variable (u : ∀ i, M →ₛₗ[jmap (p := p) (l := l) (toAway (s i))] Mi i)

/-- Compatibility witnessed by restriction maps to a further module. -/
def Agree (x : ∀ i, Mi i) : Prop :=
  ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j) (hi hj),
  ∃ (D : Type) (_ : AddCommGroup D) (_ : Module (J B) D)
    (a : Mi i →ₛₗ[jm (liftAway (s i) f hi)] D)
    (b : Mi j →ₛₗ[jm (liftAway (s j) f hj)] D),
    IsBC a ∧ (∀ y, a (u i y) = b (u j y)) ∧ a (x i) = b (x j)

variable (hu : ∀ i, IsBC (u i))

lemma dual_lift (i) (hi : IsBC (u i)) (d : M →ₗ[J A] J A) :
    ∃ d' : Mi i →ₗ[J (O i)] J (O i), ∀ y, d' (u i y) = jmap (toAway (s i)) (d y) :=
  (hi ((jm _).toSemilinearMap.comp d)).exists

variable [ZeroCast k p] [PerfectRing A p]
include hu

lemma jet_module_ext (hs : Cover s) (hp : FiniteProjective (J A) M)
    {x y : M} (h : ∀ i, u i x = u i y) : x = y := by
  obtain ⟨n,v,d,hv⟩ := hp.exists_dual_basis
  rw [← hv x, ← hv y]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  apply hs.jet_ext
  intro i
  obtain ⟨d',hd'⟩ := dual_lift u i (hu i) (d j)
  rw [← hd', ← hd', h]

variable [PerfectRing k p]

lemma Agree.dual (hs : Cover s) {x : ∀ i, Mi i} (hx : Agree u x)
    (d : M →ₗ[J A] J A)
    (di : ∀ i, Mi i →ₗ[J (O i)] J (O i))
    (h : ∀ i y, di i (u i y) = jmap (toAway (s i)) (d y)) :
    ∃ z, ∀ i, jmap (toAway (s i)) z = di i (x i) := by
  apply hs.jet_glue
  intro B _ f i j hi hj
  obtain ⟨D,_,_,a,b,ha,comm,e⟩ := hx f i j hi hj
  obtain ⟨r,hr,-⟩ := ha ((jm _).toSemilinearMap.comp (di i))
  change ∀ y, r (a y) = jmap _ (di i y) at hr
  have hr' : r.comp b = (jm _).toSemilinearMap.comp (di j) := by
    refine (hu j).ext fun y ↦ ?_
    rw [LinearMap.comp_apply, ← comm, hr]
    change _ = jmap _ (di j _)
    rw [h, h, jmap_comp, jmap_comp, toAway_liftAway, toAway_liftAway]
  rw [← hr, e]
  exact DFunLike.congr_fun hr' _

lemma jet_module_glue (hs : Cover s) (hp : FiniteProjective (J A) M)
    {x : ∀ i, Mi i} (hx : Agree u x) :
    ∃ y, ∀ i, u i y = x i := by
  obtain ⟨n,v,d,hv⟩ := hp.exists_dual_basis
  choose di hd using fun j i ↦ dual_lift u i (hu i) (d j)
  choose z hz using fun j ↦ Agree.dual u hu hs hx (d j) (di j) (hd j)
  refine ⟨∑ j, z j • v j, fun i ↦ ?_⟩
  have e : ∑ j, (di j i).smulRight (u i (v j)) = LinearMap.id := by
    refine (hu i).ext fun y ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hd, ← map_smulₛₗ,
      ← map_sum, hv, LinearMap.id_apply]
  simpa only [map_sum, map_smulₛₗ, hz, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.id_apply] using DFunLike.congr_fun e (x i)

variable {N : Type} [AddCommGroup N] [Module (JetRing p l A) N]
  {Ni : ι → Type} [∀ i, AddCommGroup (Ni i)]
  [∀ i, Module (JetRing p l (AwayAlg (s i))) (Ni i)]
  (v : ∀ i, N →ₛₗ[jmap (p := p) (l := l) (toAway (s i))] Ni i)

lemma jet_linear_glue (hs : Cover s) (hp : FiniteProjective (J A) M)
    (f : ∀ i, Ni i →ₗ[J (O i)] Mi i)
    (h : ∀ y, Agree u (fun i ↦ f i (v i y))) :
    ∃ g : N →ₗ[J A] M, ∀ i y, u i (g y) = f i (v i y) := by
  choose g hg using fun y ↦ jet_module_glue u hu hs hp (h y)
  refine ⟨⟨⟨g,?_⟩,?_⟩, fun i y ↦ hg y i⟩
  · exact fun x y ↦ jet_module_ext u hu hs hp (fun i ↦ by simp [hg])
  · exact fun a x ↦ jet_module_ext u hu hs hp (fun i ↦ by simp [hg])

lemma jet_equiv_glue (hs : Cover s) (hp : FiniteProjective (J A) M)
    (hv : ∀ i, IsBC (v i)) (hq : FiniteProjective (J A) N)
    (f : ∀ i, Mi i ≃ₗ[J (O i)] Ni i)
    (h : ∀ x, Agree v (fun i ↦ f i (u i x)))
    (h' : ∀ y, Agree u (fun i ↦ (f i).symm (v i y))) :
    ∃ e : M ≃ₗ[J A] N, ∀ i x, v i (e x) = f i (u i x) := by
  obtain ⟨g,hg⟩ := jet_linear_glue v hv u hs hq _ h
  obtain ⟨d,hd⟩ := jet_linear_glue u hu v hs hp _ h'
  refine ⟨⟨g,d,fun x ↦ ?_, fun y ↦ ?_⟩, hg⟩
  · change d (g x) = _
    refine jet_module_ext u hu hs hp (fun i ↦ ?_)
    rw [hd, hg]; exact (f i).symm_apply_apply _
  · change g (d y) = _
    refine jet_module_ext v hv hs hq (fun i ↦ ?_)
    rw [hg, hd]; exact (f i).apply_symm_apply _

lemma jet_equiv (hs : Cover s) (hp : FiniteProjective (J A) M)
    (hq : FiniteProjective (J A) N) (hv : ∀ i, IsBC (v i))
    (e : ∀ i, Mi i ≃ₗ[J (O i)] Ni i)
    (h : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i : ι), IsUnit (f (s i)) →
      ∃ (P Q : Type) (_ : AddCommGroup P) (_ : Module (J B) P)
        (_ : AddCommGroup Q) (_ : Module (J B) Q)
        (d : P ≃ₗ[J B] Q) (r : M → P) (t : N → Q),
        ∀ j hj, ∃ (a : Mi j →ₛₗ[jm (liftAway (s j) f hj)] P)
            (b : Ni j →ₛₗ[jm (liftAway (s j) f hj)] Q),
          IsBC a ∧ IsBC b ∧ (∀ x, a (u j x) = r x) ∧
          (∀ y, b (v j y) = t y) ∧ ∀ x, d (a x) = b (e j x)) :
    ∃ g : M ≃ₗ[J A] N, ∀ i x, e i (u i x) = v i (g x) := by
  refine (jet_equiv_glue u hu v hs hp hv hq e ?_ ?_).imp (fun _ h i x ↦ (h i x).symm)
  · intro x B _ f i j hi hj
    obtain ⟨P,Q,_,_,_,_,d,r,t,h⟩ := h f i hi
    obtain ⟨a,b,-,hb,ha,ht,hc⟩ := h i hi
    obtain ⟨a',b',-,-,ha',ht',hc'⟩ := h j hj
    refine ⟨Q,inferInstance,inferInstance,b,b',hb,fun _ ↦ by rw [ht,ht'],?_⟩
    dsimp only
    rw [← hc, ← hc', ha, ha']
  · intro y B _ f i j hi hj
    obtain ⟨P,Q,_,_,_,_,d,r,t,h⟩ := h f i hi
    obtain ⟨a,b,bc,-,ha,ht,hc⟩ := h i hi
    obtain ⟨a',b',-,-,ha',ht',hc'⟩ := h j hj
    refine ⟨P,inferInstance,inferInstance,a,a',bc,fun _ ↦ by rw [ha,ha'], d.injective ?_⟩
    rw [hc, hc']
    simp only [LinearEquiv.apply_symm_apply, ht, ht']

end Cover
end OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
