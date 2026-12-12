module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCohomSpec
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.ModSh.Push
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality and vanishing across a regular cut

For a line `L` on `X` over field `K`, if the cohomology of integer powers
is concentrated in degrees `0,m` with a trace duality, the analogous holds
in degrees `0,m-1` after a regular cut of degree `e` (assuming `m>1`).
We also get exactness of sections. No finiteness or smoothness hypothesis:
purely formal with the LES, naturality for section multiplication, and
given duality on `X`.

Also treat transport across an isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

structure Window (K : Type) [Field K] where
  X : Scheme.{0}
  α : K →+* X.𝒪.Sections
  L : X.Line

namespace Window

variable {K : Type} [Field K] (W : Window K)

structure Good (m s : ℤ) : Prop where
  vanish (d : ℤ) {i : ℤ} (hi : i ≠ 0) (hm : i ≠ m) :
    Subsingleton ((W.L.powMod d).H i)
  duality : W.L.HasDuality W.α m s

abbrev powMod (d : ℤ) := W.L.powMod d

abbrev S (d : ℤ) := (W.powMod d).Sections

abbrev cohomology (d i : ℤ) : Type _ := (W.powMod d).H i

local instance (d) : Module K (W.S d) := Module.compHom _ W.α
local instance (d i) : Module K (W.cohomology d i) := by
  letI := (W.powMod d).scalar W.α
  infer_instance

structure Restrict (V : Window K) where
  f : V.X ⟶ W.X
  over : f.map𝒪.LiesOver (RingHom.id _) W.α V.α
  line : f.lineMap W.L = V.L

variable {W} {V : Window K}

namespace Restrict
variable (r : W.Restrict V)

lemma reg {d : ℤ} {a : W.X.Raw} (h : (W.L ^ d).Reg a) :
    (V.L ^ d).Reg (r.f.rawMap a) := by
  rw [← r.line, ← map_zpow]
  exact h.pull r.f

def map (d : ℤ) : ModSh.Map r.f.map𝒪 (W.powMod d) (V.powMod d) :=
  r.f.map𝒪.mapLineOfEq (by change r.f.lineMap _ = _; rw [map_zpow, r.line])

def ρ (d : ℤ) : W.S d →ₗ[K] V.S d where
  toFun := (r.map d).sections
  map_add' := map_add _
  map_smul' c a := by
    change (r.map d).sections (W.α c • a) = V.α c • _
    rw [LinearMap.map_smulₛₗ, show r.f.map𝒪.sections (W.α c) = V.α c from
      DFunLike.congr_fun r.over c]

def Lifting : Prop := ∀ d, Surjective (r.ρ d)

lemma Lifting.raw {r : W.Restrict V} (h : r.Lifting) {d : ℤ} {s : V.X.Raw}
    (hs : (V.L ^ d).Reg s) :
    ∃ t, (W.L ^ d).Reg t ∧ r.f.rawMap t = s := by
  obtain ⟨a,ha⟩ := h d (LineBundle.sectionOfReg _ s hs)
  exact ⟨_, LineBundle.reg_sections _ a, funext fun x =>
    congrArg (fun u => u.app x ()) ha⟩

private theorem transfer {m n : ℤ} (u : ℤ) (t : ℤ → ℤ)
    (ht : ∀ i j, t j - t i = j - i)
    {tr : W.L.Trace W.α m (t u)} (htr : W.L.IsDualizing W.α m (t u) tr)
    (hρ : r.Lifting) (δ : ∀ i, V.cohomology i n →ₗ[K] W.cohomology (t i) m)
    (hinj : ∀ i, Injective (δ i))
    (hmul : ∀ i a (ha : (W.L ^ (u-i)).Reg a) x,
      δ u ((V.L.powMap i u _ (r.reg ha)).H n x) =
      (W.L.powMap (t i) (t u) a (by rwa [ht])).H m (δ i x))
    (hran : ∀ i x, (∀ y, r.ρ (u-i) y = 0 →
      W.L.powDual' W.α m (t u) tr (t i) (u-i) (by have := ht i u; omega) x y = 0) →
      ∃ z, δ i z = x) :
    V.L.HasDuality V.α n u := by
  let tr' : V.L.Trace V.α n u := tr.comp (δ u)
  refine ⟨tr', fun i => ?_⟩
  have ei : t i + (u-i) = t u := by have := ht i u; omega
  have sq (x) (y) :
      V.L.powDual V.α n u tr' i x (r.ρ (u-i) y) =
      W.L.powDual' W.α m (t u) tr (t i) (u-i) ei (δ i x) y := by
    rw [LineBundle.powDual'_apply]
    exact congrArg tr (hmul i _ (LineBundle.reg_sections _ y) x)
  constructor
  · intro a b e
    apply hinj i
    apply (htr.bijective ei).1
    exact LinearMap.ext fun y => by rw [← sq, ← sq, e]
  · intro ℓ
    obtain ⟨x,hx⟩ := (htr.bijective ei).2 (ℓ.comp (r.ρ (u-i)))
    obtain ⟨z,hz⟩ := hran i x (fun y hy => by rw [hx, LinearMap.comp_apply, hy, map_zero])
    refine ⟨z, LinearMap.ext fun y => ?_⟩
    obtain ⟨b,rfl⟩ := hρ _ y
    rw [sq, hz, hx]
    rfl

private theorem pow_map_sq (i j : ℤ) {a} (ha : (W.L ^ (j-i)).Reg a) :
    (r.map j).precomp (W.L.powMap i j a ha) =
    (r.map i).postcomp (V.L.powMap i j _ (r.reg ha)) := by
  exact ModSh.Map.ext (funext fun x => LinearMap.ext fun b =>
    map_mul (r.f.map𝒪 x) (show W.X.𝒪 (r.f x) from b) _)

section Iso

variable [IsIso r.f]

private theorem push_iso (d) : (r.map d).IsPush := by
  refine (ModSh.Map.isPush_iff_isClosedEmbedding
    (IsClosedImmersion.isClosedEmbedding r.f)).mpr ⟨?_,?_⟩
  · exact fun x => ConcreteCategory.bijective_of_isIso (r.f.stalkMap x)
  · exact fun y h => (h (r.f.surjective y)).elim

theorem lifting_iso : r.Lifting :=
  fun d => (r.push_iso d).bijective_sections.2

private def iso (d i) : W.cohomology d i ≃ₗ[K] V.cohomology d i :=
  .ofBijective ((r.map d).HLinear r.over i)
    ((r.push_iso d).bijective_H_closed (IsClosedImmersion.isClosedEmbedding r.f) i)

include r in
theorem good_iso {m s} (h : W.Good m s) : V.Good m s where
  vanish d i hi hm :=
    letI := h.vanish d hi hm
    (r.iso d i).surjective.subsingleton
  duality := by
    obtain ⟨tr,htr⟩ := h.duality
    refine r.transfer s (fun i => i) (fun _ _ => rfl) htr r.lifting_iso
      (fun i => (r.iso i m).symm.toLinearMap) (fun i => (r.iso i m).symm.injective)
      ?_ (fun i x _ => (r.iso i m).symm.surjective x)
    intro i a ha x
    obtain ⟨x,rfl⟩ := (r.iso i m).surjective x
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    apply (r.iso s m).injective
    rw [LinearEquiv.apply_symm_apply]
    have e := congrArg (fun u => u.H m) (r.pow_map_sq i s ha).symm
    rw [ModSh.Map.precomp_H, ModSh.Map.postcomp_H] at e
    exact DFunLike.congr_fun e x

end Iso

variable [IsClosedImmersion r.f]

/-- Cartier cut by a section of `L^e`. -/
structure Cut (e : ℤ) (g : W.X.Raw) : Prop where
  reg : (W.L ^ e).Reg g
  regular (x : W.X) : IsRegular (g x)
  ker (x : W.X) : r.f.ker.stalk x = Ideal.span {g x}

private abbrev push (d : ℤ) := r.f.map𝒪.pushMod (V.powMod d)
private abbrev counit (d : ℤ) := r.f.map𝒪.counitMod (V.powMod d)
private abbrev quoMap (d : ℤ) : (W.powMod d).Hom (r.push d) := (r.map d).transpose

omit [IsClosedImmersion r.f] in
private theorem push_spec (d) : (r.counit d).IsPush :=
  r.f.map𝒪.isPush_counitMod _

private theorem counit_bij (d) (x : V.X) : Bijective (r.counit d x) :=
  (r.push_spec d).bijective_of_isInducing
    (IsClosedImmersion.isClosedEmbedding r.f).isInducing x

private theorem push_zero (d) {x : W.X} (hx : x ∉ Set.range r.f) :
    Subsingleton (r.push d x) :=
  (ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding r.f)).mp
    (r.push_spec d) |>.2 x hx

omit [IsClosedImmersion r.f] in
private theorem counit_quoMap (d) (x : V.X) (a) :
    r.counit d x (r.quoMap d (r.f x) a) = r.f.mapOs x a :=
  (r.map d).counitMod_transpose x a


private theorem quoMap_surj (d) (x : W.X) : Surjective (r.quoMap d x) := by
  by_cases hx : x ∈ Set.range r.f
  · obtain ⟨x,rfl⟩ := hx
    intro b
    obtain ⟨a,ha⟩ := r.f.stalkMap_surjective x (r.counit d x b)
    exact ⟨a, (r.counit_bij d x).1 ((r.counit_quoMap d x a).trans ha)⟩
  · have := r.push_zero d hx
    exact fun _ => ⟨0, Subsingleton.elim ..⟩

private theorem quoMap_eq_zero (d) (x : W.X) (a : W.X.Os x) :
    r.quoMap d x a = 0 ↔ a ∈ r.f.ker.stalk x := by
  by_cases hx : x ∈ Set.range r.f
  · obtain ⟨x,rfl⟩ := hx
    rw [← (r.counit_bij d x).1.eq_iff, counit_quoMap, map_zero, r.f.stalk_ker]
    rfl
  · have := r.push_zero d hx
    have : r.f.ker.stalk x = ⊤ := by
      by_contra e
      apply hx
      rw [← (IsClosedImmersion.isClosedEmbedding r.f).isClosed_range.closure_eq,
        ← r.f.support_ker]
      exact r.f.ker.mem_support_iff_stalk_ne_top.mpr e
    rw [this]
    exact ⟨fun _ => trivial, fun _ => Subsingleton.elim ..⟩

omit [IsClosedImmersion r.f] in
private theorem section_quo (d) (x) :
    (r.counit d).sections ((r.quoMap d).sections x) = r.ρ d x := by
  ext p
  exact r.counit_quoMap d p _

namespace Cut

variable {r} {e : ℤ} {g : W.X.Raw} (h : r.Cut e g)

private abbrev mu {i j} (hij : j - i = e) :=
  W.L.powMap i j g (by rw [hij]; exact h.reg)

private theorem ses {i j} (hij : j - i = e) :
    ModSh.ShortExact (h.mu hij) (r.quoMap j) where
  inj p := (h.regular p).right
  surj := r.quoMap_surj j
  exact p x := by
    rw [quoMap_eq_zero, h.ker, Ideal.mem_span_singleton']
    rfl

private theorem exact_ρ {i j} (hij : j - i = e) :
    Exact (h.mu hij).sections (r.ρ j) := by
  intro x
  rw [← section_quo,
    show (r.counit j).sections _ = 0 ↔ (r.quoMap j).sections x = 0 from
      ((r.push_spec j).bijective_sections.1.eq_iff' (map_zero _)),
    ← (r.push j).hZero.injective.eq_iff, map_zero, ← ModSh.Hom.H_hZero,
    (h.ses hij).les.mid 0]
  change (∃ a, _) ↔ ∃ a, _
  rw [(W.powMod i).hZero.surjective.exists]
  simp_rw [ModSh.Hom.H_hZero, (W.powMod j).hZero.injective.eq_iff]

include h in
theorem exact_raw {j : ℤ} {x : W.X.Raw}
    (hx : (W.L ^ j).Reg x) (h0 : r.f.rawMap x = 0) :
    ∃ a : W.X.Raw, (W.L ^ (j-e)).Reg a ∧ g * a = x := by
  obtain ⟨a,ha⟩ := (h.exact_ρ (show j - (j-e) = e by omega)
    (LineBundle.sectionOfReg _ x hx)).mp (by ext p; exact congrFun h0 p)
  refine ⟨_, LineBundle.reg_sections _ a, ?_⟩
  rw [mul_comm]
  exact funext fun p => congrArg (fun u => u.app p ()) ha

include h in
theorem lifting {m s} (hc : W.Good m s) (hm : 1 < m) : r.Lifting := by
  intro j y
  obtain ⟨y,rfl⟩ := (r.push_spec j).bijective_sections.2 y
  have := hc.vanish (j-e) (show (1:ℤ) ≠ 0 by omega) hm.ne
  obtain ⟨x,hx⟩ := ((h.ses (show j - (j-e) = e by omega)).les.right
    (show (0:ℤ)+1 = 1 by rfl) ((r.push j).hZero y)).mp (Subsingleton.elim ..)
  obtain ⟨x,rfl⟩ := (W.powMod j).hZero.surjective x
  rw [ModSh.Hom.H_hZero] at hx
  exact ⟨x, by rw [← section_quo, (r.push j).hZero.injective hx]⟩

private def muS {i j} (hij : j - i = e) : W.S i →ₗ[K] W.S j where
  toFun := (h.mu hij).sections
  map_add' := map_add _
  map_smul' c := LinearMap.map_smul _ (W.α c)

private theorem muS_inj {i j} (hij : j - i = e) : Injective (h.muS hij) := by
  intro x y hxy
  ext p
  exact (h.ses hij).inj p (congrArg (fun u => u.app p ()) hxy)


omit [IsClosedImmersion r.f] in
private theorem transpose {m s} (tr : W.L.Trace W.α m s)
    {i j k l} (hi : i+k=s) (hj : j+l=s) (hij : j-i=e) (x) (y) :
    W.L.powDual' W.α m s tr j l hj ((h.mu hij).H m x) y =
    W.L.powDual' W.α m s tr i k hi x (h.muS (by omega) y) :=
  W.L.powDual'_powMap W.α m s tr hi hj g (by rw [hij]; exact h.reg) x y

private theorem surj_top {m s} (hc : W.Good m s) {i j} (hij : j-i=e) :
    Surjective ((h.mu hij).H m) := by
  obtain ⟨tr,htr⟩ := hc.duality
  intro z
  have hi : i + (s-i) = s := by omega
  have hj : j + (s-j) = s := by omega
  obtain ⟨ℓ,hℓ⟩ := LinearMap.dualMap_surjective_of_injective
    (h.muS_inj (show s-i - (s-j) = e by omega)) (W.L.powDual' W.α m s tr _ _ hj z)
  obtain ⟨x,hx⟩ := (htr.bijective hi).2 ℓ
  refine ⟨x, (htr.bijective hj).1 (LinearMap.ext fun y => ?_)⟩
  rw [h.transpose tr hi, hx, ← hℓ]
  rfl

include h in
private theorem quoMap_zero {m s} (hc : W.Good m s) (j) {i} (hi : i ≠ 0) (x) :
    (r.quoMap j).H i x = 0 := by
  apply ((h.ses (show j - (j-e) = e by omega)).les.mid i x).mpr
  by_cases him : i = m
  · subst i
    exact h.surj_top hc _ x
  · have := hc.vanish j hi him
    exact ⟨0, Subsingleton.elim ..⟩

end Cut

private abbrev pushScalar (j) := (r.push j).scalar W.α
attribute [local instance] pushScalar

private def isoH (j i) : ((r.push j).H i) ≃ₗ[K] V.cohomology j i :=
  .ofBijective ((r.counit j).HLinear r.over i)
    ((r.push_spec j).bijective_H_closed (IsClosedImmersion.isClosedEmbedding r.f) i)

namespace Cut
variable {r} {e : ℤ} {g : W.X.Raw} (h : r.Cut e g)

private abbrev seqn (j) := h.ses (show j - (j-e) = e by omega)

variable {n o : ℤ}

private def δ (hn : n+1=o) (j) : V.cohomology j n →ₗ[K] W.cohomology (j-e) o :=
  ((h.seqn j).connLinear W.α hn).comp (r.isoH j n).symm.toLinearMap

private theorem δ_isoH (hn : n+1=o) (j x) :
    h.δ hn j (r.isoH j n x) = (h.seqn j).conn hn x := by
  rw [δ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

private theorem δ_inj {m s} (hc : W.Good m s) (hn : n+1=o) (hn' : n ≠ 0) (j) :
    Injective (h.δ hn j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x,rfl⟩ := (r.isoH j n).surjective x
  rw [δ_isoH] at hx
  obtain ⟨y,rfl⟩ := ((h.seqn j).les.right hn x).mp hx
  rw [h.quoMap_zero hc j hn', map_zero]

private theorem isoH_push {i j} (a : (V.powMod i).Hom (V.powMod j)) (x) :
    r.isoH j n ((r.f.map𝒪.pushHom a).H n x) = a.H n (r.isoH i n x) := by
  have e : (r.counit j).precomp (r.f.map𝒪.pushHom a) = (r.counit i).postcomp a :=
    ModSh.Map.ext (funext fun p => LinearMap.ext (r.f.map𝒪.counitMod_pushHom a p))
  have h := congrArg (fun u => u.H n) e
  rw [ModSh.Map.precomp_H, ModSh.Map.postcomp_H] at h
  exact DFunLike.congr_fun h x

private theorem δ_mul (hn : n+1=o) {i j a} (ha : (W.L ^ (j-i)).Reg a) (x) :
    h.δ hn j ((V.L.powMap i j _ (r.reg ha)).H n x) =
    (W.L.powMap (i-e) (j-e) a (by rwa [sub_sub_sub_cancel_right])).H o (h.δ hn i x) := by
  obtain ⟨x,rfl⟩ := (r.isoH i n).surjective x
  rw [← isoH_push, δ_isoH, δ_isoH]
  apply (h.seqn i).conn_natural (h.seqn j) _ (W.L.powMap i j a ha)
  · exact ModSh.Hom.ext (funext fun p => LinearMap.ext fun b =>
      mul_right_comm (show W.X.Os p from b) _ _)
  · apply (r.push_spec j).ext_hom
    intro p b
    simp only [ModSh.Hom.comp_stalk, LinearMap.comp_apply]
    rw [r.f.map𝒪.counitMod_pushHom, counit_quoMap, counit_quoMap]
    exact map_mul (r.f.mapOs p) (show W.X.Os (r.f p) from b) _

include h in
theorem good {m' s' m s} (hc : W.Good m s) (hm : 1 < m)
    (hm' : m'+1=m) (hs' : s'-e=s) : V.Good m' s' where
  vanish j i hi hi' := by
    rcases hi.lt_or_gt with hneg|hpos
    · exact (V.powMod j).H_neg hneg
    · have := hc.vanish (j-e) (show i+1 ≠ 0 by omega) (by omega)
      exact (h.δ_inj hc rfl hi j).subsingleton
  duality := by
    subst s
    obtain ⟨tr,htr⟩ := hc.duality
    refine r.transfer s' (fun i => i-e) (fun _ _ => by omega) htr
      (h.lifting hc hm) (h.δ hm') (h.δ_inj hc hm' (by omega))
      (fun _ _ ha => h.δ_mul hm' ha) ?_
    intro i x hx
    suffices x ∈ Set.range ((h.seqn i).conn hm') by
      obtain ⟨z,rfl⟩ := this
      exact ⟨_, h.δ_isoH hm' i z⟩
    apply ((h.seqn i).les.left hm' x).mp
    apply (htr.bijective (show i + (s'-i-e) = s'-e by omega)).1
    rw [map_zero]
    refine LinearMap.ext fun y => ?_
    rw [h.transpose tr (show i-e + (s'-i) = s'-e by omega)]
    exact hx _ ((h.exact_ρ _ _).mpr ⟨y,rfl⟩)

end Cut
end Restrict
end Window
end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
