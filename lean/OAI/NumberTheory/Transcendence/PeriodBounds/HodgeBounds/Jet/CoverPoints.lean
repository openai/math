module

public import OAI.NumberTheory.Transcendence.Curves.Localization.Defs
public import OAI.NumberTheory.Transcendence.Curves.Cover.Tame
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBounds
import OAI.NumberTheory.Transcendence.Curves.Cover.Existence
import OAI.NumberTheory.Transcendence.Curves.Patching
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Square
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RegularCovers

/-!
# Buoys of complex coverings

Model a finite connected regular covering by a torsor, and parameterize
the components in general.

Uses Curves.Cover (RET etc.). Compare also Exponential.RR.KSplitter (freeness
at geometric points).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open SurfaceMetric MarkedSystems TopologicalSpace Set Curves

variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {p : S → U} {r : Roof p}

public lemma mem_base (C : PuncturedLineData ℂ) (z : ℂ) :
    z ∈ (line C).Base ↔ ∀ w ∈ C.holes, z ≠ w := by
  change z ∉ (line C).poles (.id _) ↔ _
  rw [Line.mem_poles, ← ne_eq, ← isUnit_iff_ne_zero]
  simpa only [line, RingHom.id_apply, isUnit_iff_ne_zero, sub_ne_zero] using
    C.divisor_unit_iff (.id _) z

namespace Harbors

lemma exists_cage (u : (U : Set ℂ)ᶜ.Finite) :
    ∃ C : PuncturedLineData ℂ, (U : Set ℂ) = (line C).Base := by
  obtain ⟨z,hz⟩ := u.exists_notMem
  refine ⟨⟨u.toFinset,z,fun _ _ _ _ h => (sub_ne_zero.mpr h).isUnit, ?_⟩, ?_⟩
  · exact fun i hi => (sub_ne_zero.mpr fun (e : z = i) => hz (e.symm ▸ u.mem_toFinset.mp hi)).isUnit
  ext
  rw [mem_base]
  simp
  exact ⟨fun h w hw e => hw (e ▸ h), fun h => Classical.byContradiction fun hx => h _ hx rfl⟩

public lemma realize (h : Kernel.SeparatorClaim.{0}) {L : Line ℂ}
    (u : (U : Set ℂ) = L.Base) (r : Roof p) :
    ∃ A : Cover L, ∃ e : r.T ≃ₜ A.Pt (.id _),
      ∀ x, A.z (e x) = r.b x := by
  have f : FinCovering r.b := ⟨r.b_reg.cover,r.b_finite⟩
  have need (s : Set ℂ) (b : r.T → s) (u : s = L.Base) (f : FinCovering b) :
      ∃ A : Cover L, ∃ e : r.T ≃ₜ A.Pt (.id _), ∀ x, A.z (e x) = b x := by
    subst s
    exact Realization.exists_cover_complex _ h b f
  exact need U r.b u f

variable {L : Line ℂ} {A : Cover L}
  {e : r.T ≃ₜ A.Pt (.id _)} (he : ∀ x, A.z (e x) = r.b x)
include he

lemma actionAux (γ : deck r.b) :
    ∃ a : A ≃ₐ[L.R] A, ∀ x v, e x (a v) = e (γ.val x) v := by
  obtain ⟨a,ha⟩ := Cover.exists_equiv_of_full
    (e.symm.trans (γ.val.trans e))
    (by intro x; obtain ⟨x,rfl⟩ := e.surjective x; simp [he, deck_act])
    (fun f hf hz => (Cover.existsUnique_pull f hf hz).exists)
  refine ⟨a,fun x v => ?_⟩
  have := DFunLike.congr_fun (congrFun ha (e x)) v
  simpa using this

lemma action :
    ∃ a : deck r.b →* (A ≃ₐ[L.R] A), ∀ γ x v,
      e x (a γ⁻¹ v) = e (γ.val x) v := by
  choose a ha using actionAux he
  have ex {g h : A ≃ₐ[L.R] A} (hh : ∀ x v, e x (g v) = e x (h v)) : g = h := by
    ext v
    apply A.pt_ext (RingHom.id ℂ)
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    apply hh
  refine ⟨⟨⟨fun γ => a γ⁻¹, ?_⟩,fun γ δ => ?_⟩,?_⟩
  · rw [inv_one]
    exact ex (ha 1)
  · exact ex fun x v => by
      change e x (a _ _) = e x (a _ (a _ _))
      rw [mul_inv_rev, ha, ha, ha]
      rfl
  · intro γ x v
    change e x (a γ⁻¹⁻¹ v) = _
    rw [inv_inv, ha]

lemma card (x : L.R →+* ℂ) : Nat.card (Sol x A) = Nat.card (deck r.b) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty r.T)
  let y := A.proj _ (e u)
  calc
    Nat.card (Sol x A) = A.deg := by
      have : Finite (Sol x A) := Sol.finite x
      let := Fintype.ofFinite (Sol x A)
      rw [Nat.card_eq_fintype_card]
      exact Sol.card _
    _ = Nat.card (A.proj _ ⁻¹' {y}) := (A.card_fiber_proj _ y).symm
    _ = Nat.card (r.b ⁻¹' {r.b u}) := by
      refine (Nat.card_congr (e.toEquiv.subtypeEquiv ?_)).symm
      intro x
      change r.b x = r.b u ↔ A.proj _ (e x) = A.proj _ (e u)
      rw [Subtype.ext_iff, @Subtype.ext_iff _ _ (A.proj _ _), Cover.coe_proj, Cover.coe_proj, he, he]
    _ = _ := by rw [Nat.card_coe_set_eq, r.b_reg.ncard]

lemma ne (x : L.R →+* ℂ) : Nonempty (Sol x A) :=
  (Nat.card_pos_iff.mp (by rw [card he]; exact Nat.card_pos)).1

lemma unique {a : deck r.b →* (A ≃ₐ[L.R] A)}
    (ha : ∀ γ x v, e x (a γ⁻¹ v) = e (γ.val x) v)
    (x : L.R →+* ℂ) (y z : Sol x A) :
    ∃! γ, y.comp (a γ⁻¹) = z := by
  apply (Function.bijective_iff_existsUnique _).mp _ z
  have : Finite (Sol x A) := Sol.finite x
  refine Function.Injective.bijective_of_nat_card_le ?_ ((card he x).le)
  intro γ δ eq
  -- If two deck maps agree over any point, they agree over
  -- a standard complex point by specialization.
  obtain ⟨m,hm,hy⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top y.toRingHom)
  obtain ⟨w,rfl⟩ := Sol.exists_over_maximal (.id ℂ) m
  obtain ⟨u,rfl⟩ := e.surjective w
  apply r.b_reg.deck_ext (x := u)
  apply e.injective
  ext v
  rw [← ha, ← ha, ← sub_eq_zero, ← map_sub]
  apply hy
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun eq v

omit he in
public theorem of_prerequisites (hs : Kernel.SeparatorClaim.{0}) : Harbors := by
  intro U hU S _ _ p r
  obtain ⟨C,hC⟩ := exists_cage hU
  obtain ⟨A,e,he⟩ := realize hs hC r
  obtain ⟨a,ha⟩ := action he
  let T : Torsor (line C).R (deck r.b) :=
    { A := A
      act := a
      nonempty := ne he
      unique := unique he ha }
  refine ⟨⟨C,T,⟨.id _, fun _ _ h => h, fun x => (e x).toRingHom,
    ?_, he, ?_, fun t => (Sol.continuous_apply t).comp e.continuous, ?_⟩,
    fun _ => rfl⟩⟩
  · intro x
    ext z
    change e x (algebraMap (line C).R A (algebraMap ℂ _ z)) = _
    rw [← IsScalarTower.algebraMap_apply, Sol.commutes]
  · intro z
    exact (Set.ext_iff.mp hC z).trans (mem_base C z)
  · exact fun γ x => RingHom.ext (ha γ x)

end Harbors

namespace Buoy

variable {A G : Type} [CommRing A] [Group G]
  {C : PuncturedLineData A} {T : Torsor C.B G} {a : A →+* ℂ}
  (e : Buoy C T a r)

include e in
lemma clear (f : T →+* ℂ) (hf : f.comp (origin C T) = a) :
    f (coord C T) ∈ U :=
  (e.line _).2 fun h hh => by
    rw [← hf]
    exact sub_ne_zero.mp (by
      have := ((C.w_clear h hh).map (algebraMap C.B T)).map f
      rw [map_sub, map_sub] at this
      exact this.ne_zero)

lemma board (f : T →+* ℂ) (hf : f.comp (origin C T) = a) :
    ∃ g y, f = T.push g (e.eval y) := by
  obtain ⟨y,hy⟩ := r.b_reg.surj ⟨_,e.clear f hf⟩
  let w := f.comp (algebraMap C.B T)
  let x : Sol w T := ⟨e.eval y, by
    have eq : (e.eval y).comp (algebraMap C.B T) = w :=
      C.hom_ext
        (DFunLike.congr_fun ((e.base y).trans hf.symm))
        ((e.value y).trans (congrArg Subtype.val hy))
    exact DFunLike.congr_fun eq⟩
  obtain ⟨g,hg⟩ := (T.bijective_pushSol x).surjective ⟨f,fun _ => rfl⟩
  exact ⟨_,y,congrArg Sol.toRingHom hg.symm⟩

lemma value_push (g) (x) :
    T.push g (e.eval x) (coord C T) = r.b x := by
  rw [T.push_apply, coord, AlgEquiv.commutes]
  exact e.value x

lemma transporter (g) (x y) (h : T.push g (e.eval x) = e.eval y) :
    ∃ γ, e.ι γ = g ∧ γ.val x = y := by
  obtain ⟨γ,rfl⟩ := r.b_reg.transitive (x := x) (y := y) (by
    ext
    rw [← e.value_push g x, h, e.value])
  let w := (e.eval x).comp (algebraMap C.B T)
  let v : Sol w T := ⟨e.eval x,fun _ => rfl⟩
  have eq := DFunLike.congr_fun ((e.act γ x).trans h.symm)
  exact ⟨γ,(T.bijective_pushSol v).injective (Sol.ext eq),rfl⟩

lemma injective : Function.Injective e.into := by
  intro x y h
  have : T.push 1 (e.eval x) = e.eval y := by
    rw [T.push_one]
    exact DFunLike.coe_injective (congrArg Subtype.val h)
  obtain ⟨γ,hγ,rfl⟩ := e.transporter _ _ _ this
  obtain rfl := e.mono (hγ.trans (map_one _).symm)
  rfl

lemma stabilizer (g) (x) : T.push g (e.eval x) ∈ range e.eval ↔ g ∈ range e.ι := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨γ,rfl,-⟩ := e.transporter _ _ _ hy.symm
    exact mem_range_self γ
  · rintro ⟨γ,rfl⟩
    rw [e.act]
    exact mem_range_self _

def translate (g : G) (x : r.T) : sea C T a :=
  ⟨_, T.push g (e.eval x), by
    refine Eq.trans ?_ (e.base x)
    ext
    simp [origin], rfl⟩

lemma proper (g) : IsProperMap (e.translate g) := by
  let b (f : sea C T a) : U := ⟨f.val (coord C T), by
    obtain ⟨f,w,hw,rfl⟩ := f
    exact e.clear _ hw⟩
  have eq : b ∘ (e.translate g) = r.b := funext fun _ => Subtype.ext (e.value_push ..)
  apply isProperMap_of_comp_of_t2 (g := b)
  · exact (continuous_pi (fun t => e.cont _)).subtype_mk _
  · exact ((continuous_apply _).comp continuous_subtype_val).subtype_mk _
  · rw [eq]
    exact FinCovering.proper ⟨r.b_reg.cover,r.b_finite⟩

lemma in_range (g) (x) :
    e.translate g x ∈ range e.into ↔ g ∈ range e.ι := by
  rw [← e.stabilizer g x]
  exact exists_congr fun y => Subtype.ext_iff.trans DFunLike.coe_fn_eq

lemma chart (f : sea C T a) : ∃ g y, e.translate g y = f := by
  obtain ⟨f,w,hw,rfl⟩ := f
  obtain ⟨g,y,rfl⟩ := e.board _ hw
  exact ⟨_,_,rfl⟩

public theorem component [Finite G] : e.Component := by
  have h : IsProperMap e.into := by
    have eq : e.into = e.translate 1 := by
      funext x
      apply Subtype.ext
      exact congrArg DFunLike.coe (T.push_one (e.eval x)).symm
    exact eq.symm ▸ e.proper 1
  refine
    { emb := (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        h.continuous e.injective h.isClosedMap).isEmbedding
      conn := isConnected_range h.continuous
      clop := ⟨h.isClosedMap.isClosed_range, ?_⟩
      stabilizer := e.stabilizer
      board := e.board _
      full := ?_ }
  · have eq : (range e.into)ᶜ =
        ⋃ g : ↥((range e.ι)ᶜ), range (e.translate g.val) := by
      ext f
      rw [mem_compl_iff,mem_iUnion]
      constructor
      · obtain ⟨g,x,rfl⟩ := e.chart f
        rw [e.in_range]
        exact fun m => ⟨⟨g,m⟩,x,rfl⟩
      · rintro ⟨⟨g,m⟩,x,rfl⟩
        rw [e.in_range]
        exact m
    rw [← isClosed_compl_iff, eq]
    exact isClosed_iUnion_of_finite fun _ => (e.proper _).isClosedMap.isClosed_range
  · intro hsurj f
    obtain ⟨g,x,rfl⟩ := e.chart f
    exact (e.in_range g x).mpr (hsurj g)

end Buoy

/-- Pullbacks of algebraic functions are holomorphic,
with bounded poles at points of the compactification. -/
@[expose] public def Keeps : Prop :=
  ∀ {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} (r : Roof p)
    {L : Line ℂ}, (U : Set ℂ) = L.Base →
    ∀ (A : Cover L) (e : r.T → A.Pt (.id _)), Continuous e →
      (∀ x, A.z (e x) = r.b x) →
      ∀ v, Kept r (fun y => e y v)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
