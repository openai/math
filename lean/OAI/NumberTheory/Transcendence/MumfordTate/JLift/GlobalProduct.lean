module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GlobalBatch

import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageFormula
import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageDepth
import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageComparison

/-!
# Full product image of the lift

Paper 1 §J-lift. Large inertia generates upstairs. Being unramified
away then gives the large integral factors in isolation.
Theorem J downstairs describes the image near one. Use this by
projecting through q, then handling the kernel near one:
each coordinate is trivial if the prime is small (finite kernel),
and the isolated large factors suffice. This gives the full
upstairs germ; rectangularize and conclude.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global

open J Groups Arith.Local Matrix Filter Topology

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}
variable {K L : IntermediateField ℚ ℂ}

def Rich (c : Cover G) (ρ : GK K →* GL n ZHat) : Prop :=
  Continuous (jointRep ρ) ∧ ∀ᶠ y in 𝓝 (1 : IntTuples n),
    (∀ p : Nat.Primes, y p ∈ c.star ℤ_[p]) → y ∈ (jointRep ρ).range

def Batch.hom (r : Batch K n) : GK K →* IntTuples n :=
  MonoidHom.pi r

abbrev Batch.family (r : Batch K n) : Family K n := fun p => rat (r p)

variable {ρ : GK K →* GL n ZHat} {b : ℕ} {r : Batch K (Fin c.m)}

namespace FineBatch

variable (h : FineBatch c ρ b r)
include h

lemma continuous : Continuous r.hom :=
  continuous_pi fun p => (h.fine p).continuous

omit h in
lemma threshold {P : Nat.Primes → Prop} :
    (∀ᶠ p in cofinite, P p) ↔ ∃ b : ℕ, ∀ p : Nat.Primes, b < p.val → P p := by
  constructor
  · intro hp
    obtain ⟨b,hb⟩ := (hp.image (fun p : Nat.Primes => p.val)).bddAbove
    exact ⟨b, fun p gt => by_contradiction (fun np => gt.not_ge (hb ⟨p,np,rfl⟩))⟩
  · rintro ⟨b,hb⟩
    have t : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
      rw [← Nat.cofinite_eq_atTop]
      exact Function.Injective.tendsto_cofinite fun _ _ e => Subtype.ext e
    exact (t.eventually (eventually_gt_atTop b)).mono hb

lemma isolated : ∀ᶠ p : Nat.Primes in cofinite, ∀ x ∈ c.H.pts ℤ_[p],
    Pi.mulSingle p x ∈ r.hom.range := by
  have gt : ∀ᶠ p : Nat.Primes in cofinite, b < p.val :=
    threshold.mpr ⟨b,fun _ => id⟩
  filter_upwards [h.full,gt] with p hp bp x hx
  refine inertia_mulSingle h.continuous p (fun ℓ ne g hg => ?_) (hp.symm ▸ hx)
  have le : globalInertia K p ≤ (rat (r ℓ)).ker :=
    iSup_le (fun ι _ => (h.fine ℓ).unram ne bp ι _)
  exact (openEmbedding_rationalize ℓ).injective
    ((show rat (r ℓ) g = 1 from le hg).trans (map_one _).symm)

lemma kernel [StructureTheory] (good : c.Good) :
    ∀ᶠ z in 𝓝 (1 : IntTuples (Fin c.m)),
      (∀ p : Nat.Primes, z p ∈ c.Z ℤ_[p]) → z ∈ r.hom.range := by
  obtain ⟨s,hs,hi⟩ := h.isolated.exists_mem
  filter_upwards [(show sᶜ.Finite from hs).eventually_all.mpr (fun p _ =>
    ((continuous_apply p).tendsto (1 : IntTuples (Fin c.m))).eventually
      (eventually_trivial good p))] with z near hz
  apply tuple_mem (isCompact_range h.continuous).isClosed
  intro p
  by_cases hp : p ∈ s
  · exact hi p hp (z p) (hz p).1
  · rw [near p hp (hz p), Pi.mulSingle_one]
    exact r.hom.range.one_mem

lemma germ [StructureTheory] (good : c.Good) (rich : Rich c ρ) :
    ∀ᶠ x in 𝓝 (1 : IntTuples (Fin c.m)), x ∈ r.hom.range ↔ ∀ p : Nat.Primes, x p ∈ c.H.pts ℤ_[p] := by
  let H := {x : IntTuples (Fin c.m) | ∀ p : Nat.Primes, x p ∈ c.H.pts ℤ_[p]}
  let q (x : IntTuples (Fin c.m)) : IntTuples n := fun p => c.q (x p)
  have hom := good.isHom_Zp
  have cq : ContinuousOn q H := continuousOn_pi.mpr fun p =>
    (hom p).continuousOn_q.comp (continuous_apply p).continuousOn fun _ hx => hx p
  have e : q 1 = 1 := funext fun p => (hom p).q_one
  have t : Tendsto q (𝓝[H] 1) (𝓝 1) := e ▸ cq 1 (fun p => (hom p).source.one_mem)
  have t' : Tendsto (fun z : GK K × IntTuples (Fin c.m) => (r.hom z.1)⁻¹ * z.2)
      (𝓝 (1,1)) (𝓝 1) := by
    simpa using! (((h.continuous.comp continuous_fst).inv.mul continuous_snd).tendsto
      (1, (1 : IntTuples (Fin c.m))))
  obtain ⟨u,hu,v,hv,k⟩ := mem_nhds_prod_iff.mp (t'.eventually (h.kernel good))
  have near := germ_range (jointRep ρ) rich.1 hu
  filter_upwards [hv,eventually_nhdsWithin_iff.mp (t.eventually (rich.2.and near))]
    with x hx nearx
  constructor
  · rintro ⟨g,rfl⟩ p
    exact ((h.fine p).mem g).1
  · intro xm
    obtain ⟨a,b⟩ := nearx xm
    obtain ⟨g,hg,eg⟩ := b (a fun p => ⟨x p,xm p,rfl⟩)
    have z : (r.hom g)⁻¹ * x ∈ r.hom.range :=
      k (a := (g,x)) ⟨hg,hx⟩ (fun p =>
        (hom p).inv_mul_Z ((h.fine p).mem g) ⟨xm p, (congrFun eg p).symm⟩)
    exact mul_inv_cancel_left (r.hom g) x ▸ r.hom.range.mul_mem ⟨g,rfl⟩ z

lemma properties : LocalProperties c.H r.family where
  semistable p := (h.fine p).st
  crystalline := threshold.mp h.crys
  unipotent p _ := (h.fine p).away
  unramified := ⟨b,fun p _ => (h.fine p).unram⟩

lemma finish (good : c.Good) (D : ∀ p : Nat.Primes, Subgroup (GL (Fin c.m) ℤ_[p]))
    (openD : ∀ p, IsOpen (SetLike.coe (D p))) (allD : ∀ᶠ p in cofinite, D p = ⊤)
    (rect : ∀ x, x ∈ r.hom.range ↔ ∀ p : Nat.Primes, x p ∈ c.H.pts ℤ_[p] ∧ x p ∈ D p) :
    HasLift c (fun p => rat (localRep ρ p)) := by
  have coord : coords (toAf.comp r.hom) = r.family :=
    funext fun p => MonoidHom.ext fun g => eval_toAf p (r.hom g)
  refine ⟨toAf.comp r.hom,openEmbedding_toAf.continuous.comp h.continuous,fun g =>
    (Model.mem_toAf (G := c.H) (r.hom g)).mpr (fun p => ((h.fine p).mem g).1),?_⟩
  rw [coord]
  refine ⟨fun p => ((h.fine p).globalLift good).projects,h.properties,?_⟩
  let S (p : Nat.Primes) := c.H.pts ℤ_[p] ∩ SetLike.coe (D p)
  have ran (p : Nat.Primes) : Set.range (r.family p) = rationalize p '' S p := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨_,(rect (r.hom g)).mp ⟨g,rfl⟩ p,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have m : Pi.mulSingle p x ∈ r.hom.range := (rect _).mpr (by
        intro q
        by_cases e : q = p
        · subst q; rw [Pi.mulSingle_eq_same]; exact hx
        · rw [Pi.mulSingle_eq_of_ne e]
          exact ⟨(good.isHom_Zp q).source.one_mem,(D q).one_mem⟩)
      obtain ⟨g,e⟩ := m
      exact ⟨g,congrArg (rationalize p) ((congrFun e p).trans (Pi.mulSingle_eq_same ..))⟩
  constructor
  · exact fun p => isCompact_range ((h.fine p).globalLift good).continuous
  · intro p
    rw [ran]
    refine Eq.mp (congrArg IsOpen ?_) ((c.H.openEmbedding_padic p).isOpenMap _
      ((openD p).preimage continuous_subtype_val))
    ext y
    exact ⟨fun ⟨x,hx,e⟩ => ⟨x.val, ⟨x.prop,hx⟩, congrArg Subtype.val e⟩,
      fun ⟨x,⟨hx,d⟩,e⟩ => ⟨⟨x,hx⟩, d,Subtype.ext e⟩⟩
  · exact threshold.mp (allD.mono fun p hp => (ran p).trans (by simp [S,hp]))
  · intro x hx
    simp_rw [ran] at hx
    choose y m e using hx
    obtain ⟨g,hg⟩ := (rect y).mpr m
    exact ⟨g,fun p => (congrArg (rationalize p) (congrFun hg p)).trans (e p)⟩

lemma exists_lift [NumberField K] [StructureTheory] (good : c.Good) (rich : Rich c ρ) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (e : K ≤ L),
      HasLift c (fun p => rat (localRep (restrict ρ e) p)) := by
  obtain ⟨L,hL,e,D,ad,od,rect⟩ :=
    rectangularize _ h.continuous _ (h.germ good rich)
  exact ⟨L,hL,e,(h.base e).finish good D od ad rect⟩

end FineBatch

lemma rich_of_report {b a : ℕ} {l : List (Row c)}
    (d : ImageDescription ρ c b a l) [NumberField L] (e : K ≤ L) :
    Rich c (restrict ρ e) :=
  ⟨d.rep.continuous_joint.comp (continuous_subtype_val.subtype_mk _),
    (d.germ_base e).mono (fun _ hx => hx.mpr)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global
