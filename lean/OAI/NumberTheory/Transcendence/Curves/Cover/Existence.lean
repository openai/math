module

public import OAI.NumberTheory.Transcendence.Curves.Cover.Tame
public import OAI.NumberTheory.Transcendence.Curves.Localization.Defs
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHPV

/-!
# Full faithfulness and complex existence

We show the functor to finite covering spaces is fully faithful over
algebraically closed fields. And (using the separation lemma) we
show essential surjectivity when working over ℂ; descent will follow.
-/

@[expose] public section
noncomputable section

open Filter Topology Module

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] [IsAlgClosed k] {L : Line k}

variable (A : Cover L) {ι : k →+* ℂ}

lemma pt_mem_range (p : A.Pt ι) (h : A.z p ∈ Set.range ι) (a : A) :
    p a ∈ Set.range ι := by
  obtain ⟨x,hx⟩ := h
  have hne : L.d.eval₂ (RingHom.id k) x ≠ 0 := by
    apply mt (congrArg ι)
    rw [Polynomial.hom_eval₂, hx, map_zero]
    exact (A.eval_isUnit p).ne_zero
  let g : A.Fiber (RingHom.id k) x → A.Fiber ι (A.z p) :=
    fun q => ⟨q.val.map ι,(congrArg ι q.property).trans hx⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (Sol.ext fun b => ι.injective (congrArg (fun q => q.val b) h))
  have hc := (A.card_fiber hne).trans (A.card_fiber (A.eval_isUnit p).ne_zero).symm
  obtain ⟨q,hq⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hc⟩).2 ⟨p,rfl⟩
  exact ⟨_,congrArg (fun r => r.val a) hq⟩

lemma algebraize_ground {f : A.Pt ι → ℂ} (h : TameFn A.z f)
    (hf : ∀ p, A.z p ∈ Set.range ι → f p ∈ Set.range ι) :
    ∃ a : A, ∀ p : A.Pt ι, p a = f p := by
  let B := A.map ι
  let e : Change ι A B := A.change ι
  let g : B.Pt (RingHom.id ℂ) ≃ₜ A.Pt ι := e.homeo rfl
  have hz p : A.z (g p) = B.z p := e.z_homeo rfl p
  obtain ⟨b,hb⟩ := B.algebraize (h.comp g.continuous hz)
  have ge p a : g p a = p (e a) := e.homeo_apply rfl p a
  let := ι.toAlgebra
  obtain ⟨r,hr⟩ := (Algebra.linearMap k ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  have proj (x : ℂ) (hx : x ∈ Set.range ι) : ι (r x) = x := by
    obtain ⟨y,rfl⟩ := hx
    exact congrArg ι (DFunLike.congr_fun hr y)
  have aux (t : B) : ∃ a : A, ∀ p, A.z (g p) ∈ Set.range ι → g p a = ι (r (p t)) := by
    induction t using e.induction with
    | add t u ih ik =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨c,hc⟩ := ik
      exact ⟨a+c, fun p hp => by simp [ha _ hp,hc _ hp]⟩
    | smul x a =>
      refine ⟨r x • a,fun p hp => ?_⟩
      obtain ⟨y,hy⟩ := A.pt_mem_range (g p) hp a
      rw [Algebra.smul_def, map_mul, Sol.commutes, Algebra.smul_def, map_mul, Sol.commutes,
        ← ge, ← hy, RingHom.id_apply, mul_comm x]
      change _ = ι (r (y • x))
      rw [map_smul, smul_eq_mul, map_mul, mul_comm]
  obtain ⟨a, ha⟩ := aux b
  have he : e a = b := by
    refine B.eq_of_eval (RingHom.id ℂ) (Set.infinite_range_of_injective ι.injective)
      fun p hp => ?_
    rw [← hz] at hp
    rw [← ge, ha p hp, hb p]
    exact proj _ (hf _ hp)
  refine ⟨a, fun q => ?_⟩
  obtain ⟨p,rfl⟩ := g.surjective q
  rw [ge, he]
  exact hb p

theorem existsUnique_pull {A B : Cover L} (f : B.Pt ι → A.Pt ι)
    (hf : Continuous f) (hz : ∀ p, A.z (f p) = B.z p) :
    ∃! g : A →ₐ[L.R] B, pull g = f := by
  choose g hg using fun a => B.algebraize_ground ((A.tame_eval ι a).comp hf hz)
    (fun p hp => A.pt_mem_range (f p) ((hz p).symm ▸ hp) a)
  change ∀ a p, p (g a) = f p a at hg
  let G : A →ₐ[L.R] B := {
    toFun := g
    map_one' := B.pt_ext ι fun p => by simp [hg]
    map_mul' := fun _ _ => B.pt_ext ι fun p => by simp [hg]
    map_zero' := B.pt_ext ι fun p => by simp [hg]
    map_add' := fun _ _ => B.pt_ext ι fun p => by simp [hg]
    commutes' := fun r => B.pt_ext ι fun p => by
      have e : A.res (f p) = B.res p := L.sol_ext (hz p)
      rw [hg]; exact DFunLike.congr_fun e r }
  have h : pull G = f := funext fun p => Sol.ext fun a => hg a p
  exact ⟨G,h,fun _ e => pull_injective ι (Eq.trans e h.symm)⟩

open MumfordTate.M.RH in
theorem Clopen.assemblyStep : Clopen where
  exists_idempotent A ι S h := by
    classical
    let f (p : A.Pt ι) : ℂ := if p ∈ S then 1 else 0
    have hf : TameFn A.z f := by
      constructor
      · intro s x hs _
        by_cases hx : s x ∈ S
        · exact analyticAt_const.congr ((hs.eventually (h.2.eventually_mem hx)).mono
            fun _ h => (ite_eq_left h).symm)
        · exact analyticAt_const.congr ((hs.eventually (h.1.isOpen_compl.eventually_mem hx)).mono
            fun _ h => (ite_eq_right h).symm)
      · intro s x _
        refine (Moderate.const (1 : ℂ)).of_isBigO (.of_bound 1 (.of_forall fun y => ?_))
        by_cases hy : s y ∈ S <;> simp [f,hy]
    have hr (p : A.Pt ι) : f p ∈ Set.range ι := by
      by_cases hp : p ∈ S
      · exact ⟨1,by simp [f,hp]⟩
      · exact ⟨0,by simp [f,hp]⟩
    obtain ⟨a,ha⟩ := A.algebraize_ground hf (fun p _ => hr p)
    exact ⟨a,A.pt_ext ι fun p => by by_cases hp : p ∈ S <;> simp [ha,f,hp],
      fun p => by simp [ha,f]⟩

end OAI.NumberTheory.Transcendence.Curves.Cover

namespace OAI.NumberTheory.Transcendence.Curves

namespace Line

lemma baseEval_ext {L : Line ℂ} {r s : L.R}
    (h : ∀ z, L.baseEval z r = L.baseEval z s) : r = s := by
  refine sub_eq_zero.mp (L.zero_of_eval (RingHom.id ℂ) Set.infinite_univ
    (fun z _ hz => ?_))
  rw [map_sub]
  exact sub_eq_zero.mpr (h ⟨z, mt (L.mem_poles ..).mp hz.ne_zero⟩)

open MumfordTate.M.RH in
lemma unit_of_eval_ne {L : Line ℂ} {r : L.R} (h : ∀ z, L.baseEval z r ≠ 0) :
    IsUnit r := by
  have ht : TameFn Subtype.val (fun z => (L.baseEval z r)⁻¹) := by
    constructor
    · intro s a hs ha
      exact ((L.tame_baseEval r).hol hs ha).inv (h _)
    · intro s a ha
      refine .of_meromorphicAt (L.meromorphicAt_eval (s := L.baseEval ∘ s) ?_ r).inv
      simpa using! ha
  obtain ⟨t,e⟩ := L.rational ht
  exact isUnit_iff_exists_inv.mpr ⟨t,baseEval_ext (fun z => by simp [e,h])⟩

end Line

namespace Realization

variable (L : Line ℂ) {X : Type} [TopologicalSpace X]

-- Package parameter so fields depend definitionally on proof hp.
structure Model where
  proj : X → L.Base
  fin : FinCovering proj
  sep : Kernel.SeparatorClaim.{0}

namespace Model
variable {L} (m : Model L (X := X))

def A : Type := ↥(tameAlgebra (Subtype.val ∘ m.proj))

instance : CommRing m.A := by unfold A; infer_instance

def ev (x : X) : m.A →+* ℂ where
  toFun a := a.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma ext {a b : m.A} (h : ∀ x, m.ev x a = m.ev x b) : a = b :=
  Subtype.ext (funext h)

instance : Algebra L.R m.A := RingHom.toAlgebra {
  toFun r := ⟨_, (L.tame_baseEval r).comp m.fin.covering.continuous (fun _ => rfl)⟩
  map_one' := m.ext fun x => map_one (L.baseEval (m.proj x))
  map_zero' := m.ext fun x => map_zero (L.baseEval (m.proj x))
  map_add' a b := m.ext fun x => map_add (L.baseEval (m.proj x)) a b
  map_mul' a b := m.ext fun x => map_mul (L.baseEval (m.proj x)) a b }

lemma ev_algebraMap (x : X) (r : L.R) :
    m.ev x (algebraMap L.R m.A r) = L.baseEval (m.proj x) r := rfl

instance (y : L.Base) : Fintype (Pfiber m.proj y) :=
  letI := m.fin.finite y
  Fintype.ofFinite _
open MumfordTate.M.RH in
lemma separates (y : L.Base) [DecidableEq (Pfiber m.proj y)] (i : Pfiber m.proj y) :
    ∃ a : m.A, ∀ j : Pfiber m.proj y, m.ev j.val a = if j = i then 1 else 0 := by
  have hp := m.fin.covering
  let T := Covering.action hp
  obtain ⟨F,hi,hj,hF,d,B,-,hB⟩ := m.sep T.act T.act_refl (fun p q => Equiv.ext (T.act_trans p q)) y i
  let f (x : X) := F (m.proj x) ⟨x,rfl⟩
  have e z (j : Pfiber m.proj z) : f j.val = F z j := by
    obtain ⟨j,hj⟩ := j
    change m.proj j = z at hj
    subst z
    rfl
  have hf : TameFn (Subtype.val ∘ m.proj) f := by
    constructor
    · intro s a hs h
      refine ((hF (m.proj (s a)) ⟨s a,rfl⟩).comp (x := a) (f := (Subtype.val ∘ m.proj) ∘ s) h).congr ?_
      filter_upwards [hs.eventually (hp.eventually_monodromy_direct (s a))] with z hz
      refine (congrArg (fun b => F b ((T.act (direct (m.proj (s a)) b)) ⟨s a,rfl⟩))
        (toU_coe (m.proj (s z)))).trans ?_
      exact (e _ _).symm.trans (congrArg (fun q => f q.val) hz)
    · intro s a h
      refine ((Moderate.const B).mul (((Moderate.const 1).add
        (Moderate.of_meromorphicAt h).norm).pow d)).of_isBigO
        (.of_bound 1 (.of_forall fun z => ?_))
      rw [one_mul]
      exact (hB _ _).trans (le_abs_self _)
  refine ⟨⟨f,hf⟩, fun j => (e _ j).trans ?_⟩
  split_ifs with h
  · rw [h,hi]
  · exact hj _ h

lemma trace_exists :
    ∃ t : m.A →ₗ[L.R] L.R, ∀ a y,
      L.baseEval y (t a) = ∑ x : Pfiber m.proj y, m.ev x.val a := by
  have aux (a : m.A) : ∃ r, ∀ y, L.baseEval y r = ∑ x : Pfiber m.proj y, m.ev x.val a := by
    simpa only [finsum_eq_sum_of_fintype] using!
      L.rational ((show TameFn _ (fun x => m.ev x a) from a.property).trace m.fin)
  choose t ht using aux
  refine ⟨⟨⟨t,?_⟩,?_⟩, ht⟩
  · intro a b
    exact Line.baseEval_ext fun y => by simp [ht, Finset.sum_add_distrib]
  · intro r a
    refine Line.baseEval_ext fun y => ?_
    rw [smul_eq_mul,map_mul,ht,ht, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ev_algebraMap, show m.proj x.val = y from x.property]
    rfl

lemma injection (y : L.Base) :
    ∃ t : m.A →ₗ[L.R] (Pfiber m.proj y → L.R), Function.Injective t := by
  classical
  obtain ⟨t,ht⟩ := m.trace_exists
  choose b hb using m.separates y
  let G := Matrix.of fun i j => t (b i * b j)
  have hG : G.det ≠ 0 := by
    have h : (L.baseEval y).toRingHom.mapMatrix G = 1 := by
      ext i j
      simp [G,ht,hb,Matrix.one_apply]
      simp [eq_comm]
    apply mt (congrArg (L.baseEval y).toRingHom)
    rw [RingHom.map_det, h, Matrix.det_one, map_zero]
    exact one_ne_zero
  let mul (a : m.A) : m.A →ₗ[L.R] m.A :=
    { toFun := fun z => a * z
      map_add' := mul_add a
      map_smul' := fun r z => mul_smul_comm r a z }
  refine ⟨LinearMap.pi (fun i => t.comp (mul (b i))),
    (injective_iff_map_eq_zero _).mpr fun a ha => ?_⟩
  have hk i : t (b i * a) = 0 := congrFun ha i
  have aux (z : L.Base) (hz : L.baseEval z G.det ≠ 0) (x : Pfiber m.proj z) :
      m.ev x.val a = 0 := by
    let e := (Covering.action m.fin.covering).act (direct y z)
    let M := Matrix.of fun i j => m.ev (e j).val (b i)
    have hg : (L.baseEval z).toRingHom.mapMatrix G = M * M.transpose := by
      ext i j
      simp [G,ht, Matrix.mul_apply, M]
      rw [← e.sum_comp]
    change (L.baseEval z).toRingHom G.det ≠ 0 at hz
    rw [RingHom.map_det,hg,Matrix.det_mul] at hz
    obtain ⟨j,rfl⟩ := e.surjective x
    by_contra h
    apply (left_ne_zero_of_mul hz)
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => m.ev (e k).val a,
      mt (congrFun · j) h, ?_⟩
    funext i
    have h := ht (b i * a) z
    rw [hk, map_zero, ← e.sum_comp] at h
    simp only [map_mul] at h
    exact h.symm
  apply m.ext
  intro x
  obtain ⟨u,hu⟩ := m.separates (m.proj x) ⟨x,rfl⟩
  have h : t (u * a) = 0 := by
    suffices G.det * t (u * a) = 0 from (mul_eq_zero.mp this).resolve_left hG
    refine Line.baseEval_ext fun z => ?_
    rw [map_zero, map_mul, mul_eq_zero, ht]
    refine or_iff_not_imp_left.mpr fun hz => Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, aux z hz i, mul_zero]
  simpa [h,hu] using (ht (u * a) (m.proj x)).symm

instance : Module.Finite L.R m.A :=
  let ⟨t, ht⟩ := m.injection (toU _ 0)
  .of_injective t ht

instance : Module.Free L.R m.A :=
  let ⟨t,ht⟩ := m.injection (toU _ 0)
  Free.of_equiv (LinearEquiv.ofInjective t ht).symm

def pt (y : L.Base) (x : Pfiber m.proj y) :
    Sol (L.baseEval y).toRingHom m.A where
  toRingHom := m.ev x.val
  commutes' r := (m.ev_algebraMap _ _).trans
    (congrArg (fun z => L.baseEval z r) x.property)

lemma splitting (y : L.Base) : Sol.IsSplitting (m.pt y) := by
  classical
  have hi : Function.Injective (m.pt y) := by
    intro x x' h
    obtain ⟨a,ha⟩ := m.separates y x'
    by_contra hne
    have e : m.ev x.val a = m.ev x'.val a := DFunLike.congr_fun h a
    rw [ha,ha,ite_eq_right hne,ite_eq_left rfl] at e
    exact zero_ne_one e
  have := Sol.finite (A := m.A) (L.baseEval y).toRingHom
  let := Fintype.ofFinite (Sol (L.baseEval y).toRingHom m.A)
  refine .of_injective hi (le_antisymm
    ((Fintype.card_le_of_injective _ hi).trans (Sol.card_le _)) ?_)
  obtain ⟨_,ht⟩ := m.injection y
  simpa using LinearMap.finrank_le_finrank_of_injective ht

instance : Algebra.Etale L.R m.A := by
  let b := Module.finBasis L.R m.A
  rw [EtaleTrace.etale_iff_discr b]
  refine Line.unit_of_eval_ne fun y => ?_
  have hs := m.splitting y
  have h := hs.reindex (Fintype.equivFinOfCardEq hs.card).symm
  change (L.baseEval y).toRingHom _ ≠ 0
  rw [h.discr b]
  exact pow_ne_zero _ ((Sol.IsSplitting.iff_isUnit_det b).mp h).ne_zero

lemma realizes :
    ∃ C : Cover L, ∃ e : X ≃ₜ C.Pt (RingHom.id ℂ), ∀ x, C.z (e x) = m.proj x := by
  let C := Cover.ofRing L m.A
  let f (x : X) : C.Pt (RingHom.id ℂ) := {
    toRingHom := m.ev x
    commutes' r := by
      rw [IsScalarTower.algebraMap_apply ℂ L.R C]
      exact (m.ev_algebraMap x _).trans ((L.baseEval _).commutes _) }
  have hz x : C.z (f x) = m.proj x :=
    (m.ev_algebraMap x _).trans (L.baseEval_t _)
  have hz' : IsLocalHomeomorph (Subtype.val ∘ m.proj) :=
    ((isOpen_U _).isOpenEmbedding_subtypeVal.isLocalHomeomorph).comp
      m.fin.covering.isLocalHomeomorph
  have hc : Continuous f :=
    (Sol.continuous_iff f).mpr fun a => (show TameFn (Subtype.val ∘ m.proj)
      (fun x => f x a) from (a : m.A).property).continuous hz'
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e : m.proj x = m.proj y := Subtype.ext (by rw [← hz, ← hz,h])
      have : (⟨x,e⟩ : Pfiber m.proj (m.proj y)) = ⟨y,rfl⟩ :=
        (m.splitting _).injective (Sol.ext fun a => DFunLike.congr_fun h a)
      exact congrArg Subtype.val this
    · intro q
      let y : L.Base := C.proj _ q
      have r : C.res q = L.baseEval y := L.sol_ext (L.baseEval_t y).symm
      let q' : Sol (L.baseEval y).toRingHom m.A :=
        ⟨q.toRingHom, fun r₀ => DFunLike.congr_fun r r₀⟩
      obtain ⟨x,hx⟩ := (m.splitting y).bijective.2 q'
      exact ⟨x.val, Sol.ext fun a => DFunLike.congr_fun hx a⟩
  rw [← show C.z ∘ f = Subtype.val ∘ m.proj from funext hz] at hz'
  have ho := (hz'.of_comp (C.isLocalHomeomorph_z _) hc).isOpenMap
  exact ⟨C,IsHomeomorph.homeomorph f ⟨hc,ho,hf⟩,hz⟩

end Model

theorem exists_cover_complex (hs : Kernel.SeparatorClaim.{0}) (p : X → L.Base) (hp : FinCovering p) :
    ∃ C : Cover L, ∃ e : X ≃ₜ C.Pt (RingHom.id ℂ), ∀ x, C.z (e x) = p x :=
  Model.realizes ⟨p,hp,hs⟩

end Realization
end OAI.NumberTheory.Transcendence.Curves
