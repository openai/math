module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheetAPI

/-!
# Stabilizer frames and evaluation on a fiber
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {G H K J : Type}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [Group J] [TopologicalSpace J]
variable {σ : Sheeting G S} {τ : Sheeting K T} {s : S} {t : T}
variable {i : H →ₜ* G} {k' : J →ₜ* K}

def Sheeting.stab (σ : Sheeting G S) (s : S) : Subgroup G where
  carrier := {g | σ g s = s}
  one_mem' := by simp
  mul_mem' := by simp; intros; simp [*]
  inv_mem' := by
    intro g hg
    change σ g⁻¹ s = s
    rw [map_inv]
    exact (congrArg (fun t => (σ g)⁻¹ t) (show σ g s = s from hg).symm).trans
      (Shuffle.inv_apply_apply ..)

/-- Identify a group with the stabilizer, including topology. -/
structure IsSheetStab (σ : Sheeting G S) (s : S) (i : H →ₜ* G) : Prop where
  isEmbedding : Topology.IsEmbedding i
  fixes (h : H) : σ (i h) s = s
  mem {g : G} (hg : σ g s = s) : ∃ h, i h = g


def subgroupIncl (U : Subgroup G) : U →ₜ* G where
  toMonoidHom := U.subtype
  continuous_toFun := continuous_subtype_val

theorem IsSheetStab.stab (σ : Sheeting G S) (s) :
    IsSheetStab σ s (subgroupIncl (σ.stab s)) :=
  ⟨.subtypeVal, fun h => h.property, fun hg => ⟨⟨_, hg⟩,rfl⟩⟩

theorem IsSheetStab.exists_factor (p : IsSheetStab σ s i) (φ : K →ₜ* G)
    (h : ∀ k, σ (φ k) s = s) :
    ∃ ψ : K →ₜ* H, ∀ k, i (ψ k) = φ k := by
  choose f hf using fun k => p.mem (h k)
  exact ⟨{
    toFun := f
    continuous_toFun := p.isEmbedding.continuous_iff.mpr (by simpa [Function.comp_def, hf] using φ.continuous)
    map_one' := p.isEmbedding.injective (by simp [hf])
    map_mul' _ _ := p.isEmbedding.injective (by simp [hf]) }, hf⟩

/-- Normalized choice of transversals for a transitive sheet set. -/
structure CrossSection (σ : Sheeting G S) (s : S) where
  rep : S → G
  rep_self : rep s = 1
  send (t : S) : σ (rep t) s = t

def SheetTransitive.cross (h : SheetTransitive σ) (s) : CrossSection σ s := by
  classical
  exact {
    rep t := if t = s then 1 else (h.2 s t).choose
    rep_self := by simp
    send t := by split; · simp [*]
                 exact (h.2 s t).choose_spec }


namespace CrossSection

variable (c : CrossSection σ s) (p : IsSheetStab σ s i)

theorem back_fixed (g t) : σ ((c.rep (σ g t))⁻¹ * g * c.rep t) s = s := by
  simp [c.send]
  simpa only [c.send] using (σ (c.rep (σ g t))).inv_apply_apply s

/-- Stabilizer cocycle. -/
def back (g : G) (t : S) : H :=
  (p.mem (c.back_fixed g t)).choose

theorem back_val (g t) :
    i (c.back p g t) = (c.rep (σ g t))⁻¹ * g * c.rep t :=
  (p.mem (c.back_fixed g t)).choose_spec

theorem square (g t) :
    g * c.rep t = c.rep (σ g t) * i (c.back p g t) := by rw [back_val, mul_assoc _ g, mul_inv_cancel_left]

@[simp]
theorem back_one (t) : c.back p 1 t = 1 :=
  p.isEmbedding.injective (by simp [back_val])

@[simp]
theorem back_mul (g g' t) : c.back p (g*g') t = c.back p g (σ g' t) * c.back p g' t :=
  p.isEmbedding.injective (by simp [back_val,mul_assoc])

@[simp]
theorem back_stab (h) : c.back p (i h) s = h :=
  p.isEmbedding.injective (by simp [back_val,p.fixes,c.rep_self])

theorem continuous_back [IsTopologicalGroup G] (t) : Continuous (fun g => c.back p g t) := by
  apply p.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, back_val]
  have l := (locallyDiscrete σ.continuous).comp (fun a => c.rep (a t))
  exact (l.continuous.inv.mul continuous_id').mul continuous_const

end CrossSection


universe u

/-- Action on objects over sheets. -/
structure SheetAction (σ : Sheeting G S) (M : Type u) where
  ma : G → S → M → M
  one (s : S) (m) : ma 1 s m = m
  mul (g h : G) (s : S) (m) : ma (g*h) s m = ma g (σ h s) (ma h s m)

namespace SheetAction

variable {M : Type u} (A : SheetAction σ M)

def Parallel (m : S → M) : Prop := ∀ g s, m (σ g s) = A.ma g s (m s)

def Fixed (s : S) (i : H →ₜ* G) (m : M) : Prop := ∀ h, A.ma (i h) s m = m

variable (tr : SheetTransitive σ) (p : IsSheetStab σ s i)

theorem fixed_of_parallel (p : IsSheetStab σ s i) {m} (h : A.Parallel m) :
    A.Fixed s i (m s) := fun _ => by rw [← h, p.fixes]


theorem parallel_extend (c : CrossSection σ s) (p : IsSheetStab σ s i)
    {m} (h : A.Fixed s i m) :
    A.Parallel (fun t => A.ma (c.rep t) s m) := by
  intro g t
  have e := congrArg (fun x => A.ma x s m) (c.square p g t)
  simpa only [A.mul, c.send, h _, p.fixes] using e.symm

/-- Evaluation bijection. -/
def fiberEquiv (tr : SheetTransitive σ) (p : IsSheetStab σ s i) :
    {m // A.Parallel m} ≃ {u // A.Fixed s i u} where
  toFun m := ⟨m.val s, A.fixed_of_parallel p m.property⟩
  invFun u := ⟨_, A.parallel_extend (tr.cross s) p u.property⟩
  left_inv m := Subtype.ext (funext fun t => by
    simpa only [(tr.cross s).send] using (m.property ((tr.cross s).rep t) s).symm)
  right_inv u := Subtype.ext (by simp [CrossSection.rep_self, A.one])

def fiberHomeomorph [TopologicalSpace M] (tr : SheetTransitive σ) (p : IsSheetStab σ s i)
    (h : ∀ g s, Continuous (A.ma g s)) :
    {m // A.Parallel m} ≃ₜ {u // A.Fixed s i u} where
  toEquiv := A.fiberEquiv tr p
  continuous_toFun := ((continuous_apply s).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun t =>
    (h ((tr.cross s).rep t) s).comp continuous_subtype_val).subtype_mk _

end SheetAction
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
