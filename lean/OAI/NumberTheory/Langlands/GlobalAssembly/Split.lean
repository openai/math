module

public import OAI.NumberTheory.Langlands.GlobalBasic
public import OAI.NumberTheory.Langlands.GlobalAssembly.Formation
import OAI.NumberTheory.Langlands.Hom
import OAI.NumberTheory.Langlands.Idele.ArchScalar
import OAI.NumberTheory.Langlands.NormBaseChange
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import OAI.NumberTheory.Langlands.NormModulus

/-!
# The split global formation
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open GroupTheory.Langlands

open WeilAtlas CFT

variable [GlobalFormation]

abbrev Root := Atlas P (pack ℚ)

variable (T : Root)

theorem norm_section {F G : GObj} (f : F →+* G) (t : Multiplicative ℝ) :
    P.norm f (IdeleClass.sectionTime G t) = IdeleClass.sectionTime F t := by
  rw [IdeleClass.sectionTime_apply, IdeleClass.sectionTime_apply]
  exact IdeleClass.norm_split ..

structure Light where
  s : Multiplicative ℝ →ₜ* T.W
  gal (t) : T.gal (s t) = 1
  psi (n t) : (T.rel n).ψ (s t) = IdeleClass.sectionTime (T.L n) t
  comm (t w) : Commute w (s t)

theorem has_pin {F : GObj} (a : Arrow (pack ℚ) F) :
    Nonempty (Pin T a (T.root.over a)) := by
  have p := T.root.res a
  rw [a.comp_id] at p
  exact ⟨p⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem light_exists : Nonempty (Light T) := by
  refine Exists.elim (T.C.central T.sep
    (fun n => IdeleClass.sectionTime (T.L n)) ?_ ?_) (fun s h => ⟨⟨s,h.1,h.2.1,h.2.2⟩⟩)
  · intro n t g
    change classAct _ g (IdeleClass.sectionTime _ _) = _
    rw [classAct_apply, ← IdeleClass.mk_sectionTime, IdeleClass.map_mk, Idele.map_sectionTime_self,
      IdeleClass.mk_sectionTime]
    rfl
  · intro n t w hw e
    obtain ⟨p⟩ := has_pin T (T.f n).toArrow
    obtain ⟨x, rfl⟩ := p.lift w (by
      apply T.basis.antitone (Nat.le_succ n)
      change _ ∈ (T.f (n+1)).range
      rw [← (T.f (n+1)).ker]
      exact hw)
    change (T.rel (n+1)).ψ _ = _ at e
    change (T.rel n).ψ _ = _
    rw [← p.cl_stage rfl, p.cl_kernel (T.cut n) x hw, e]
    exact norm_section (F := T.L n) (G := T.L _) (T.i n).base t

theorem Light.cl {T} (l : Light T) {F : GObj} {a : Arrow (pack ℚ) F}
    {D : Type} [Group D] [TopologicalSpace D] (p : Pin T a D)
    {x : D} {t} (e : p.incl x = l.s t) :
    p.cl x = IdeleClass.sectionTime F t := by
  obtain ⟨n,b,d⟩ := (T.eventually_cut a).exists
  rw [p.cl_kernel d x (by rw [e,l.gal,map_one]), e, l.psi,norm_section]

@[expose] def clock : T.W →ₜ* Multiplicative ℝ :=
  (IdeleClass.time ℚ).comp T.root.cl

/-- Presentation of this Weil group as the product of time and its kernel. -/
structure Split (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] extends Light T where
  incl : TimeGroup K →ₜ* T.W
  emb : IsClosedEmbedding incl
  onto : Function.Surjective incl
  gamma (x) : T.gal (incl x) = TimeGroup.gal K x
  time (x) : clock T (incl x) = x.1
  section_time (t) : incl (t,1) = s t

theorem split_exists :
    ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K) (_ : GalCompact K)
      (_ : SecondCountableTopology K), Nonempty (Split T K) := by
  obtain ⟨l⟩ := light_exists T
  let t := clock T
  have ct : Continuous t := t.continuous
  have ts (r) : t (l.s r) = r := by
    change IdeleClass.time ℚ (T.root.cl _) = _
    rw [l.cl T.root (x := l.s r) (t := r) rfl]
    exact IdeleClass.time_sectionTime ..
  let K := t.toMonoidHom.ker
  have : CompactSpace K := by
    have ht : IsProperMap t := (IdeleClass.isProperMap_time ℚ).comp T.root.proper
    exact isCompact_iff_compactSpace.mp (ht.isCompact_preimage isCompact_singleton)
  let i : TimeGroup K →ₜ* T.W := {
    toFun x := ↑x.2 * l.s x.1
    map_one' := by simp
    map_mul' x y := by
      simp only [Prod.snd_mul, Prod.fst_mul, Subgroup.coe_mul, map_mul]
      exact (l.comm _ _).mul_mul_mul_comm ..
    continuous_toFun := (continuous_subtype_val.comp continuous_snd).mul (by fun_prop)
  }
  have ti (x) : t (i x) = x.1 := by
    change t (_ * _) = _
    rw [map_mul,ts, show t x.2 = 1 from x.2.prop, one_mul]
  let e : TimeGroup K ≃ₜ T.W := {
    toFun := i
    invFun w := (t w,⟨w / l.s (t w), show t _ = 1 by rw [map_div,ts,div_self']⟩)
    left_inv x := Prod.ext (ti x) (Subtype.ext (by
      change i x / l.s (t (i x)) = _
      rw [ti]
      exact mul_div_cancel_right ..))
    right_inv _ := div_mul_cancel ..
    continuous_toFun := i.continuous
    continuous_invFun := by fun_prop }
  let g : K →ₜ* AbsGal ℚ := T.gal.comp ⟨K.subtype,continuous_subtype_val⟩
  have ig (x) : T.gal (i x) = g x.2 := by
    change T.gal (_ * _) = _
    rw [map_mul,l.gal,mul_one]
    rfl
  have cg : IsClosed (Set.range g) := (isCompact_range g.continuous).isClosed
  have sg : Function.Surjective g := by
    intro σ
    refine (closure_minimal ?_ cg) (T.C.dense σ)
    rintro _ ⟨w,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective w
    exact ⟨_,(ig x).symm⟩
  let : GalCompact K := { projection := g, projection_surjective := sg }
  have sc : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set T.W))
  exact ⟨K,inferInstance,inferInstance,inferInstance,sc,⟨⟨l,i,e.isClosedEmbedding,e.surjective,
    ig, ti, fun r => one_mul _⟩⟩⟩

variable {T} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    (S : Split T K) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (i : ClosureHom ℚ F) (j : ClosureHom ℚ E)

@[expose] def Split.pin : Pin T (arrow i) (ZF K i) where
  gal := ZF.gal K i
  incl := S.incl.comp (ZF.subtype K i)
  emb := by
    apply S.emb.comp
    have e := ZF.subtype_isOpenEmbedding K i
    exact ⟨e.isEmbedding,
      (ZF.subtype K i).toMonoidHom.range.isClosed_of_isOpen e.isOpen_range⟩
  comm x := (S.gamma _).trans (ZF.galMap_gal K i x).symm
  lift w h := by
    obtain ⟨y,rfl⟩ := S.onto w
    rw [S.gamma] at h
    obtain ⟨x,rfl⟩ := (ZF.mem_range_subtype_iff K i y).mpr h
    exact ⟨x,rfl⟩

@[expose] def Split.family : ClassFamily K where
  cl i := (S.pin i).cl

theorem Split.root_strict :
    T.root.Strict (S.pin i) (arrow i) (S.pin i).incl.toMonoidHom :=
  ⟨Arrow.comp_id _, fun _ => rfl⟩

theorem Split.compat {i : ClosureHom ℚ F} {j : ClosureHom ℚ E} (a : MotionArc K i j) :
    (∀ x, S.family.cl i (a.map x) = IdeleClass.norm a.f.base (S.family.cl j x)) ∧
    (∀ x, ver a.map.toMonoidHom (S.family.cl j).toMonoidHom x =
      IdeleClass.map a.f.base (S.family.cl i x)) := by
  refine (S.pin i).compat (S.pin j) (arrow a.f) _ (S.incl (1,a.k)) ?_ ?_
  · rw [S.gamma]
    exact a.eq
  · intro x
    change S.incl (ZF.subtype K i (a.map x)) = _
    rw [a.subtype_map, map_mul,map_mul,map_inv,div_eq_mul_inv]
    rfl

theorem Split.separates : S.family.Separates := by
  intro x h
  apply S.emb.injective
  rw [map_one]
  apply T.C.separated
  intro n
  let f := (T.f n).toClosureHom
  have g : IsGalois ℚ (T.L n) := (RingHom.isGalois_algebraMap _ _).mp <|
    (Subsingleton.elim f.base (algebraMap ℚ (T.L n))) ▸ (T.f n).gal
  obtain ⟨y,rfl,hy⟩ := h _ f
  constructor
  · change (T.f n).q (T.gal (S.incl _)) = _
    rw [S.gamma, ← ZF.galMap_gal]
    change _ ∈ (T.f n).q.ker
    rw [(T.f n).ker]
    exact ⟨_,rfl⟩
  · exact ((S.pin f).cl_stage (n := n) rfl y).symm.trans hy

theorem Split.base : IsWeilBase S.family where
  isTopAb i := (S.pin i).isTopAb
  cl_map a := (S.compat a).1
  ver_cl a := (S.compat a).2
  separates := S.separates
  time_cl i x := by
    rw [← IdeleClass.time_norm i.base]
    exact (congrArg (IdeleClass.time ℚ) ((S.root_strict i).cl_norm x).symm).trans
      (S.time (ZF.subtype K i x))
  cl_time i t := S.cl (S.pin i) (S.section_time t)

end OAI.NumberTheory.Langlands.GlobalAssembly
