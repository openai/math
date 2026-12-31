module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Readback
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracRestrict

@[expose] public section
noncomputable section

/-! # Readback on a common span -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites TopologicalSpace
open scoped CompactlySupported

variable {k : Type} [CommRing k]
variable {D E C : Display k} {F : DisplayMap C D} {F' : DisplayMap C E}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace Pattern.Twist

variable (t : Pattern.Twist Y X)

theorem ts (f : C_c(X, ℝ)) :
    tsupport (fun y => t.factor y * f (t.base y)) = t.base ⁻¹' tsupport f := by
  rw [tsupport, tsupport, t.base.preimage_closure]
  exact congrArg closure (Set.ext fun y => by simp [(t.pos y).ne'])

def mapSigned (f : C_c(X, ℝ)) : C_c(Y, ℝ) where
  toFun y := t.factor y * f (t.base y)
  continuous_toFun := t.continuous.mul (f.continuous.comp t.base.continuous)
  hasCompactSupport' := by
    rw [HasCompactSupport, t.ts]
    exact t.base.isCompact_preimage.mpr f.hasCompactSupport

/-- Change of scale on continuous signed profiles. -/
def signedProfiles : C_c(X, ℝ) ≃ₗ[ℝ] C_c(Y, ℝ) where
  toFun := t.mapSigned
  map_add' _ _ := by ext; exact mul_add ..
  map_smul' _ _ := by ext; exact mul_left_comm ..
  invFun := t.symm.mapSigned
  left_inv f := by
    ext x
    change (_⁻¹ * (t.factor (t.base.symm x) * f (t.base (t.base.symm x)))) = _
    rw [t.base.apply_symm_apply, inv_mul_cancel_left₀ (t.pos _).ne']
  right_inv g := by
    ext y
    change _ * ((t.factor (t.base.symm _))⁻¹ * g (t.base.symm (t.base y))) = _
    rw [t.base.symm_apply_apply,mul_inv_cancel_left₀ (t.pos _).ne']

theorem signedProfiles_apply (f y) :
    t.signedProfiles f y = t.factor y * f (t.base y) := rfl

theorem signedProfiles_symm (f) :
    t.signedProfiles.symm f = t.symm.signedProfiles f := rfl

theorem signedProfiles_ts (f) :
    tsupport (t.signedProfiles f) = t.base ⁻¹' tsupport f := t.ts f

theorem signedProfiles_mono : Monotone t.signedProfiles :=
  fun _ _ e y => mul_le_mul_of_nonneg_left (e _) (t.pos y).le

def regionOf (s : Compacts X) : Compacts Y :=
  ⟨_, t.base.isCompact_preimage.mpr s.isCompact⟩

theorem twist_regionOf (s) :
    (Pattern.baseOn s).twist t = Pattern.baseOn (t.regionOf s) :=
  Pattern.ext' rfl fun _ => mul_zero _

theorem twist_profile {s} {a : Pattern X} (h : a.Profile s) :
    (a.twist t).Profile (t.regionOf s) :=
  ⟨by rw [← h.foot]; rfl, t.continuous.mul (h.continuous.comp t.base.continuous)⟩

end Pattern.Twist

namespace Marks

/-- Agreement of orders upon pullback. -/
def Across (M : Marks X D) (N : Marks Y E) (F : DisplayMap C D) (F' : DisplayMap C E)
    (t : Pattern.Twist Y X) : Prop :=
  ∀ a, (M.ord a).restrict F = (N.ord (a.twist t)).restrict F'

namespace Across

variable {M : Marks X D} {N : Marks Y E} {t : Pattern.Twist Y X}
variable (h : M.Across N F F' t)
include h

theorem symm : N.Across M F' F t.symm := by
  intro b
  rw [h, Pattern.symm_twist]

theorem low (s) :
    (M.m s).restrict F = (N.m (t.regionOf s)).restrict F' := by
  unfold m
  rw [h, t.twist_regionOf]

theorem patch (s) :
    (M.patch s).restrict F = (N.patch (t.regionOf s)).restrict F' :=
  congrArg Display.Eqn.patch (h.low s)

variable [IsSite C] [IsSite D] [IsSite E]

/-- The signed ideals correspond too. -/
theorem frac (m : M.Fracs) (n : N.Fracs) {s : Compacts X} {f : C_c(X, ℝ)}
    (ts : tsupport f ⊆ (s : Set X)) :
    ((M.frac s f).restrict F).image (h.patch s).ge =
      (N.frac (t.regionOf s) (t.signedProfiles f)).restrict F' := by
  obtain ⟨a,b,pa,pb,e⟩ := Pattern.exists_diff ts
  obtain ⟨i,p⟩ := m.signed_of_diff pa pb e
  have ef (y) : t.signedProfiles f y = (a.twist t) y - (b.twist t) y := by
    rw [t.signedProfiles_apply,e,mul_sub]
    rfl
  obtain ⟨j,q⟩ := n.signed_of_diff (t.twist_profile pa) (t.twist_profile pb) ef
  have clip := congrArg (fun I => (I.restrict F).image (h.patch s).ge) i.clip
  rw [Frac.restrict_mul,Marks.m0_eq,Frac.restrict_frac,h.low,Frac.image_mul,Frac.image_frac] at clip
  have clip' := congrArg (fun I => I.restrict F') j.clip
  rw [Frac.restrict_mul,Marks.m0_eq,Frac.restrict_frac] at clip'
  have left := congrArg (fun I => (I.restrict F).image (h.patch s).ge) p
  rw [Frac.restrict_mul,Frac.restrict_frac,Frac.restrict_frac,h,h,
    Frac.image_mul,Frac.image_frac,Frac.image_frac] at left
  have right := congrArg (fun I => I.restrict F') q
  rw [Frac.restrict_mul,Frac.restrict_frac,Frac.restrict_frac] at right
  obtain ⟨K,k⟩ := (n.inv (t.twist_profile pb)).exists_pair
  have k' := congrArg (fun I => I.restrict F') k.symm.mul_eq
  rw [Frac.restrict_mul,Frac.restrict_frac,Marks.m0_eq,Frac.restrict_frac] at k'
  rw [← clip, ← clip', ← k', mul_right_comm, mul_assoc, left, mul_right_comm (K.restrict F'),
    mul_assoc, right]

end Across
end Marks

namespace Readback

variable {G H : Ground} [G.Places] [H.Places] [G.OrbitRules]
variable {M : Marks G.Pt D} {N : Marks H.Pt E}
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E} {w : UnaryWitness T S}
variable (r : Readback w M N)

abbrev edit : Pattern.Twist H.Pt G.Pt := Ground.ptPush r.pt r.factor r.pos

/-- Correspondence on signed profiles. -/
abbrev profiles : C_c(G.Pt, ℝ) ≃ₗ[ℝ] C_c(H.Pt, ℝ) :=
  r.edit.signedProfiles

theorem profiles_apply (f x) :
    r.profiles f (r.pt x) = r.factor (G.place x) * f x := by
  rw [Pattern.Twist.signedProfiles_apply]
  simp [edit, Ground.ptPush]

theorem regionOf_cell [H.OrbitRules] (v) :
    r.edit.regionOf (G.cell v) = H.cell v := by
  refine SetLike.coe_injective (Set.ext (r.pt.surjective.forall.mpr (fun x => ?_)))
  change G.place (r.pt.symm (r.pt x)) = v ↔ H.place (r.pt x) = v
  rw [r.pt.symm_apply_apply,r.place]

theorem eqn_edit (a) :
    w.eqn (M.ord a) = N.ord (a.twist r.edit) :=
  r.ord (Ground.ptPush_match ..)

theorem across (span : ∀ I, I.restrict F = (w.eqn I).restrict F') :
    M.Across N F F' r.edit := by
  intro a
  rw [span,r.eqn_edit]

end Readback
end OAI.NumberTheory.Langlands.FundamentalCurve
