module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KPeak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KProof
public import OAI.NumberTheory.Langlands.Genuine
import OAI.NumberTheory.Langlands.PeterWeyl

/-!
# Kernel: from the abstract proof to motion groups

Build the family of all finite-place models. Every local irreducible unitary
on W-tilde occurs on restriction; if they all satisfy the conductor/self-twist
requirements then the projection to the genuine Weil group is injective.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open URep URep.Class

variable (K : Type) [Group K] [TopologicalSpace K]

lemma separates_time [IsTopologicalGroup K] [CompactSpace K] [T2Space K] :
    Separates (TimeGroup K) := by
  intro g hg
  by_cases h : g.2 = 1
  · let t (a : TimeGroup K) := a.1.toAdd
    have ct : Continuous t := continuous_fst
    have ne : t g ≠ 0 := fun e => hg (Prod.ext e h)
    let c := (Real.pi / t g : ℝ)
    let χ : TimeGroup K →ₜ* ℂ := {
      toFun a := Complex.exp ((c * t a : ℝ) * Complex.I)
      map_one' := by
        have e : t 1 = 0 := rfl
        simp [e]
      map_mul' a b := by
        rw [show t (a*b) = t a + t b from rfl, mul_add, Complex.ofReal_add,
          add_mul, Complex.exp_add]
      continuous_toFun := by fun_prop
    }
    have hu (a) : ‖χ a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    use line χ hu
    rw [dim_line, char_line, Nat.cast_one]
    change Complex.exp ((c * t g : ℝ) * Complex.I) ≠ 1
    rw [show c * t g = Real.pi from div_mul_cancel₀ _ ne, Complex.exp_pi_mul_I]
    norm_num
  · obtain ⟨X,hX⟩ := exists_urep_separates h
    use X.cl.comp (ContinuousMonoidHom.snd _ _)
    rw [char_comp, dim_comp, char_cl, dim_cl]
    intro e
    rw [map_one] at hX
    exact hX ((rho_one_iff ..).mpr e)

variable [GalCompact K] [Stabilizers K] [FullLocal K] [FullLocalBasic K]

structure Site where
  F : Type
  [field : Field F]
  [nf : NumberField F]
  ι : ClosureHom ℚ F
  v : FinPlace F
  P : Prolong K ι v

attribute [instance] Site.field Site.nf

open WeilDegree

variable {K} {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} (P : Prolong K ι v)

def place : PlaceData where
  W := P.W
  N := P.proj.toMonoidHom.ker
  inertia := by
    intro g hg
    change P.proj g = 1 at hg
    have e := P.degree_proj g
    rw [hg,map_one] at e
    exact e.symm

variable (K) in
def family (s : Site K) : PlaceData := place s.P

omit [Stabilizers K] [FullLocal K] [FullLocalBasic K] in
lemma separates_Z : Separates (ZF K ι) := separates_time _

lemma occurs (x : Class P.W) (hx : x.Simple) : ∃ y : Class (ZF K ι), Part x (y.comp P.locW) := by
  let d := Real.log (resCard v.Comp)
  let t (a : ZF K ι) := a.1.toAdd / d
  have hd : 0 < d := Real.log_pos (by exact_mod_cast one_lt_resCard v.Comp)
  apply occurrence separates_Z P.locW P.locW_injective t _ _ _ x hx
  · exact continuous_fst.div_const _
  · intro a b; exact add_div a.1.toAdd b.1.toAdd _
  · intro g
    unfold t
    rw [P.locW_apply, P.time_locFin, LocalWeil.ntime_apply_na, P.degree_proj]
    exact mul_div_cancel_right₀ _ hd.ne'

theorem genuine (S : Shrink (family K)) (C : Clear (family K))
    (D : ∀ s, Input (family K s)) : GenuineWeil K where
  proj_injective {F} _ _ {ι v} P := by
    let s : Site K := ⟨F, ι, v, P⟩
    apply (injective_iff_map_eq_one P.proj).mpr
    intro x hx
    apply P.locW_injective
    rw [map_one]
    by_contra ne
    obtain ⟨y,hy⟩ := separates_Z _ ne
    have e : Kills (y.comp P.locW) (place P).N := kills (i := s) S C D _
    have h := e x hx
    rw [char_comp, dim_comp] at h
    exact hy h

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
