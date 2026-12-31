module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Script
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.DegreeOne
public import OAI.NumberTheory.Langlands.LocalWeil.Degree

/-!
# Arithmetic script inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

set_option autoImplicit false


open _root_.NumberField WeilDegree _root_.Filter

variable {F : Type} [Field F] [NumberField F]

structure Fades (p : ℕ) (U : ℕ → OpenSubgroup (AbsGal F)) : Prop where
  anti : Antitone U
  normal (n) : (U n).toSubgroup.Normal
  index : ∃ C : ℕ, ∀ n, (U n).toSubgroup.index ≤ C^n
  finitely : ∀ᶠ v : FinPlace F in cofinite, ∀ n, ∀ x ∈ AbsGal.inertia v.Comp,
    v.loc.galMap x ∈ U n
  isolated (n x) : x ∈ U 1 → x ^ p ∈ U n → x ∈ U n

theorem Fades.inter {p} {U V : ℕ → OpenSubgroup (AbsGal F)}
    (h : Fades p U) (k : Fades p V) : Fades p (fun n ↦ U n ⊓ V n) where
  anti _ _ le := inf_le_inf (h.anti le) (k.anti le)
  normal n := by
    have h₁ := h.normal n
    have h₂ := k.normal n
    exact inferInstanceAs ((U n).toSubgroup ⊓ (V n).toSubgroup).Normal
  index := by
    obtain ⟨a,ha⟩ := h.index
    obtain ⟨b,hb⟩ := k.index
    refine ⟨a*b, fun n ↦ ?_⟩
    rw [mul_pow]
    exact Subgroup.index_inf_le.trans (Nat.mul_le_mul (ha n) (hb n))
  finitely := by
    filter_upwards [h.finitely,k.finitely] with v hv kv
    exact fun n x hx ↦ ⟨hv n x hx, kv n x hx⟩
  isolated n x hx hp := ⟨h.isolated n x hx.1 hp.1, k.isolated n x hx.2 hp.2⟩

variable {E : Type} [Field E] [NumberField E]

def Samples (β C : ℝ) (tick : AbsGal F → 𝓞 E → Prop) : Prop :=
  ∀ᶠ u in degreeOne F, ∀ g, ∃ t,
    tick (g * u.aFrob * g⁻¹) t ∧ house (t : E) ≤ C * (u.q : ℝ)^β

variable {v : FinPlace F}

def speed (w : LocalWeil v.Comp) (β : ℝ) : ℝ :=
  (v.q : ℝ)^((deg w : ℝ) * β)

def signal (w : LocalWeil v.Comp) : AbsGal F :=
  v.loc.galMap (LocalWeil.toGalois _ w)

def tiny (H : OpenSubgroup (AbsGal v.Comp)) : Subgroup (AbsGal F) :=
  (H.toSubgroup ⊓ AbsGal.inertia v.Comp).map v.loc.galMap.toMonoidHom

theorem stable {H : OpenSubgroup (AbsGal v.Comp)} (h : H.toSubgroup.Normal) (g : AbsGal v.Comp)
    (x : AbsGal F) (hx : x ∈ tiny H) :
    v.loc.galMap g * x * (v.loc.galMap g)⁻¹ ∈ tiny H := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hn : (H.toSubgroup ⊓ AbsGal.inertia v.Comp).Normal := inferInstance
  exact ⟨_,hn.conj_mem y hy g,by rw [map_mul,map_mul,map_inv]; rfl⟩

structure Station (v : FinPlace F) (E : Type) [Field E] [NumberField E] where
  w : LocalWeil v.Comp
  β : ℝ
  nonneg : 0 ≤ β
  H : OpenSubgroup (AbsGal v.Comp)
  normal : H.toSubgroup.Normal
  U : ℕ → OpenSubgroup (AbsGal F)
  fades : Fades v.p.val U
  tick : AbsGal F → 𝓞 E → Prop
  C : ℝ
  nn : 0 ≤ C
  samples : Samples β C tick

def Station.script (A : Station v E) : Script (AbsGal F) E where
  I := tiny A.H
  w := signal A.w
  speed := speed A.w A.β
  speed_pos := Real.rpow_pos_of_pos (by exact_mod_cast v.q_pos) _
  tick := A.tick
  near n g h := g*h⁻¹ ∈ A.U n

def Wide (w : LocalWeil v.Comp) : Prop :=
  (∃ ι : ClosureHom ℚ F, Function.Surjective ι.galMap) ∧ 0 < deg w

def Service (perm : Permit) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {E : Type} [Field E] [NumberField E]
    {v : FinPlace F} (A : Station v E),
      A.script.Live perm ∧ (Wide A.w → A.script.LiveTwo perm)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
