module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Reg

/-!
# Finite partitions of complexes on closed sets

Suppose A on X maps to complexes B_j on closed subspaces Y_j,
termwise isomorphism on stalks onto the product indexed by j
with the point lying in Y_j. Then the same is true after one skyscraper
step, and this implies an isomorphism from the Godement cochains
of A to the product of those of B_j.
-/

public section

namespace OAI.NumberTheory.Transcendence

open Function Topology Filter

namespace Site.G
variable {X : Type} [TopologicalSpace X]
  {A : (TopSite X).pt → Type*}

lemma top_surjective_global [∀ x, Nonempty (A x)] (x : X) :
    Surjective (fun s => global (A := A) s x) := by
  intro z
  induction z using G.inductionOn with
  | of_germ U s h =>
    obtain ⟨t, ht⟩ := TopSite.exists_extend s
    exact ⟨t, (global_eq_germ t h).trans
      (congrArg (fun f => germ f h) (funext fun q => funext (ht q)))⟩

lemma top_global_eq {s t : ∀ x, A x} {x : X} :
    global s x = global t x ↔ ∀ᶠ y in 𝓝 x, s y = t y := by
  constructor
  · let h : (TopSite X).ptOver (⊤ : TopologicalSpace.Opens X) x := ⟨trivial⟩
    rw [global_eq_germ s h, global_eq_germ t h, germ_eq]
    rintro ⟨V,hV,_,_,e⟩
    exact (TopSite.eventually_mem hV.down).mono fun y hy => e y ⟨hy⟩
  · intro e
    obtain ⟨V,hV,he⟩ := TopSite.exists_open_forall e
    let h : (TopSite X).ptOver V x := ⟨hV⟩
    rw [global_eq_germ s h, global_eq_germ t h]
    exact congrArg (fun f => germ f h) (funext fun q => funext fun w => he q w.down)
end Site.G

lemma Cx.bijective_pi_H_of_bijective {J : Type*} {A : Cx} {B : J → Cx}
    (u : ∀ j, A ⟶ₖ B j)
    (h : ∀ i, Bijective (fun x j => (u j).f i x)) (i : ℤ) :
    Bijective (fun x j => (u j).H i x) := by
  have eq : Cx.pi.HEquiv B i ∘ ((Cx.pi.lift u).H i) = fun x j => (u j).H i x :=
    funext fun x => funext (Cx.pi.π_lift_H u x)
  rw [← eq]
  exact (Cx.pi.HEquiv B i).bijective.comp ((Cx.pi.lift u).qiso_of_bijective h i)

namespace CxSh.Arrow

variable {J : Type*}

section General
variable {S : Site} {T : J → Site} {A : CxSh S} {B : ∀ j, CxSh (T j)}

abbrev FiberIndex (u : ∀ j, A.Arrow (B j)) (p : S.pt) :=
  (j : J) × {q : (T j).pt // (u j).base q = p}

abbrev fiberMap (u : ∀ j, A.Arrow (B j)) (p : S.pt) (k : FiberIndex u p) :
    A.stalk p ⟶ₖ (B k.1).stalk k.2 :=
  (u k.1).appAt k.2.property

/-- Termwise isomorphism onto the tuple of stalks at all points of the fiber. -/
@[expose] def Partition (u : ∀ j, A.Arrow (B j)) : Prop :=
  ∀ p i, Bijective (fun x k => (fiberMap u p k).f i x)

variable {u : ∀ j, A.Arrow (B j)}

lemma Partition.H (h : Partition u) (p : S.pt) (i : ℤ) :
    Bijective (fun x k => (fiberMap u p k).H i x) :=
  Cx.bijective_pi_H_of_bijective _ (h p) i

lemma Partition.all_points (h : Partition u) (i : ℤ) :
    Bijective (fun (x : ∀ p, (A.stalk p).E i) j q =>
      ((u j).app q).f i (x ((u j).base q))) := by
  constructor
  · intro x y hxy
    refine funext fun p => (h p i).1 (funext ?_)
    rintro ⟨j,q,rfl⟩
    exact congrFun (congrFun hxy j) q
  · intro y
    choose x hx using fun p => (h p i).2 (fun k => y k.1 k.2)
    exact ⟨x, funext fun j => funext fun q => congrFun (hx _) ⟨j,q,rfl⟩⟩

private lemma extract_global_bij (A : CxSh S) (i : ℤ) :
    Bijective (fun x p =>
      (extractEval A.stalk (Sh.const S Unit) p ()).f i x) := by
  constructor
  · intro x y h
    exact (extractEval_bijective _ _ i).1 (funext fun p => funext fun _ => congrFun h p)
  · intro y
    obtain ⟨x,h⟩ := (extractEval_bijective A.stalk (Sh.const S Unit) i).2 (fun p _ => y p)
    exact ⟨x,funext fun p => congrFun (congrFun h p) ()⟩

lemma Partition.sky_global (h : Partition u) (i : ℤ) :
    Bijective (fun x j =>
      ((u j).sky.onSection (.unit _ (Sh.const _ Unit))).f i x) := by
  rw [← (Bijective.piMap (fun j => extract_global_bij (B j) i)).of_comp_iff']
  refine Eq.mpr (congrArg Bijective ?_) ((h.all_points i).comp (extract_global_bij A i))
  refine funext fun x => funext fun j => funext fun q => ?_
  exact Cx.Hom.congr_f ((u j).extract_sky q)
    ((A.sky.sectionEval (Sh.const S Unit) ((u j).base q) ()).f i x)

end General

private lemma eventually_closed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsClosedMap f)
    {p : X} (P : Y → Prop)
    (h : ∀ q, f q = p → ∀ᶠ y in 𝓝 q, P y) :
    ∀ᶠ x in 𝓝 p, ∀ q, f q = x → P q := by
  have hm : p ∉ f '' (interior {q | P q})ᶜ := by
    rintro ⟨q,hq,he⟩
    exact hq (mem_interior_iff_mem_nhds.mpr (h q he))
  filter_upwards [(hf _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds hm] with x hx q he
  exact @interior_subset _ _ {q | P q} q (by_contra fun hq => hx ⟨q,hq,he⟩)

variable [Finite J] {X : Type} [TopologicalSpace X]
  {Y : J → Type} [∀ j, TopologicalSpace (Y j)]
  {A : CxSh (TopSite X)} {B : ∀ j, CxSh (TopSite (Y j))}
  {u : ∀ j, A.Arrow (B j)}

open Site (G)

lemma Partition.sky (h : Partition u) (hc : ∀ j, IsClosedEmbedding (u j).base) :
    Partition (fun j => (u j).sky) := by
  intro p i
  let pull (j) (s : ∀ x, (A.stalk x).E i) := fun y => ((u j).app y).f i (s ((u j).base y))
  let lift (s : ∀ x, (A.stalk x).E i) : (A.sky.stalk p).E i := G.global s p
  have surj : Surjective lift := G.top_surjective_global p
  have formula (s) (k : FiberIndex u p) :
      (fiberMap (fun j => (u j).sky) p k).f i (lift s) =
        G.global (pull k.1 s) k.2 := by
    obtain ⟨j,y,hy⟩ := k
    dsimp only [lift]
    subst p
    exact (u j).base.gOver_global (fun y => ((u j).app y).f i) s
  constructor
  · intro s t he
    obtain ⟨s,rfl⟩ := surj s
    obtain ⟨t,rfl⟩ := surj t
    have hall : ∀ᶠ x in 𝓝 p, ∀ j y, (u j).base y = x → pull j s y = pull j t y := by
      rw [eventually_all]
      intro j
      apply eventually_closed (hc j).isClosedMap
      intro y hy
      apply G.top_global_eq.mp
      exact (formula s ⟨j,y,hy⟩).symm.trans ((congrFun he ⟨j,y,hy⟩).trans (formula t ⟨j,y,hy⟩))
    apply G.top_global_eq.mpr
    filter_upwards [hall] with x hx
    refine (h x i).1 (funext ?_)
    rintro ⟨j,y,rfl⟩
    exact hx j y rfl
  · intro z
    have ex (j : J) : ∃ t : ∀ y, ((B j).stalk y).E i, ∀ y (hy : (u j).base y = p),
        G.global t y = z ⟨j,y,hy⟩ := by
      by_cases hf : ∃ y, (u j).base y = p
      · obtain ⟨y,hy⟩ := hf
        obtain ⟨t,he⟩ := G.top_surjective_global (A := fun q => ((B j).stalk q).E i) y
          (z ⟨j,y,hy⟩)
        refine ⟨t,fun y' hy' => ?_⟩
        obtain rfl := (hc j).injective (hy'.trans hy.symm)
        exact he
      exact ⟨0,fun y hy => (hf ⟨y,hy⟩).elim⟩
    choose t ht using ex
    obtain ⟨s,he⟩ := (h.all_points i).2 t
    refine ⟨lift s, funext fun k => (formula s k).trans ?_⟩
    rw [show pull k.1 s = t k.1 from congrFun he k.1]
    exact ht k.1 k.2 k.2.property

lemma Partition.step (h : Partition u) (hc : ∀ j, IsClosedEmbedding (u j).base)
    (n : ℕ) : Partition (fun j => (u j).step n) := by
  induction n with
  | zero => exact h.sky hc
  | succ n ih => exact ih.sky hc

lemma Partition.step_global (h : Partition u) (hc : ∀ j, IsClosedEmbedding (u j).base)
    (n : ℕ) (i : ℤ) :
    Bijective (fun x j =>
      (((u j).step n).onSection (.unit _ (Sh.const _ Unit))).f i x) := by
  cases n with
  | zero => exact h.sky_global i
  | succ n => exact (h.step hc n).sky_global i

private lemma semi_tuple {K : Type*} {M : ℕ → Cx} {N : K → ℕ → Cx}
    {F : Cx.Semi M} {D : ∀ k, Cx.Semi (N k)} (f : ∀ k, F.Hom (D k))
    (hf : ∀ n i, Bijective (fun x k => ((f k).app n).f i x)) (i : ℤ) :
    Bijective (fun x k => (f k).tot.f i x) :=
  (Equiv.piComm _).bijective.comp (Bijective.piMap (fun n => hf n (Cx.Tower.vdeg i n)))

lemma Partition.rg (h : Partition u) (hc : ∀ j, IsClosedEmbedding (u j).base)
    (i : ℤ) :
    Bijective (fun x j => (u j).rg.f i x) := by
  have ht := semi_tuple (fun j => (u j).cosimp.sec (.unit _ (Sh.const _ Unit)))
    (fun n => h.step_global hc n) i
  rw [← (Bijective.piMap (fun j => (B j).cochainUnpack_bijective _ i)).of_comp_iff']
  refine Eq.mpr (congrArg Bijective ?_) (ht.comp (A.cochainUnpack_bijective _ i))
  exact funext fun x => funext fun j => Cx.Hom.congr_f
    ((u j).unpack_onCochains (.unit _ (Sh.const _ Unit))) x

lemma Partition.rgH (h : Partition u) (hc : ∀ j, IsClosedEmbedding (u j).base)
    (i : ℤ) :
    Bijective (fun x j => (u j).rg.H i x) :=
  Cx.bijective_pi_H_of_bijective _ (h.rg hc) i

end CxSh.Arrow
end OAI.NumberTheory.Transcendence
