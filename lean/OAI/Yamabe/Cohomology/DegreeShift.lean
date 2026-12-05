module

public import OAI.Yamabe.Cohomology.Presheaf

namespace OAI

/-! Shifting grading, with unchanged differential. -/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.Cohomology.AlexanderSpanier
namespace RationalComplex

variable (X : RationalComplex) (k : ℤ)

/-- Regrading without sign; a degree `n` element was in degree `n-k`. -/
@[implicit_reducible] def shift : RationalComplex where
  carrier := X
  d := X.d
  p n := X.p (n-k)
  project_comp m n x := by rw [X.project_comp]; simp only [sub_left_inj]
  d_comp_d := X.d_comp_d
  d_project n x := by rw [X.d_project,show n-k+1 = n+1-k by omega]

theorem shift_p (n) (x : X) : (X.shift k).p n x = X.p (n-k) x := rfl

theorem shift_d (x : X) : (X.shift k).d x = X.d x := rfl

/-- Removing shift on cohomology. -/
def unshift : (X.shift k).H ≃ₗ[ℚ] X.H where
  __ := X.cl ∘ₗ (X.shift k).representative
  invFun a := (X.shift k).cl (X.representative a)
  left_inv a := (X.rcl_map (X.shift k).cl (fun x => (X.shift k).cl_d x)
    ((X.shift k).dr a)).trans ((X.shift k).clr _)
  right_inv a := ((X.shift k).rcl_map X.cl X.cl_d (X.dr a)).trans (X.clr _)

theorem unshift_cl {x : X} (dx : X.d x = 0) :
    X.unshift k ((X.shift k).cl x) = X.cl x :=
  (X.shift k).rcl_map _ X.cl_d dx

theorem unshift_symm_cl {x : X} (dx : X.d x = 0) :
    (X.unshift k).symm (X.cl x) = (X.shift k).cl x := by
  rw [← unshift_cl X k dx,LinearEquiv.symm_apply_apply]

theorem unshift_π (n : ℤ) (a) :
    X.unshift k ((X.shift k).π n a) = X.π (n-k) (X.unshift k a) := by
  obtain ⟨x,dx,rfl⟩ := (X.shift k).cl_surjective a
  rw [(X.shift k).π_cl n dx]
  rw [shift_d] at dx
  rw [unshift_cl X k dx,X.π_cl _ dx,shift_p,unshift_cl _ _ (by rw [X.d_project,dx,map_zero])]

theorem shift_classHasDegree (n : ℤ) (a) :
    (X.shift k).ClassHasDegree n a ↔ X.ClassHasDegree (n-k) (X.unshift k a) := by
  rw [ClassHasDegree,ClassHasDegree,← unshift_π,EmbeddingLike.apply_eq_iff_eq]

theorem shift_vanishes (n : ℤ) :
    (X.shift k).Vanishes n ↔ X.Vanishes (n-k) := by
  simp only [Vanishes,shift_classHasDegree]
  rw [← (X.unshift k).forall_congr_right]
  simp

end RationalComplex

namespace RationalComplex.Hom

variable {X : RationalComplex} {Y : RationalComplex} (f : X.Hom Y) (k : ℤ)

def shift : (X.shift k).Hom (Y.shift k) where
  f := f.f
  d := f.d
  p _ := f.p _

theorem shift_apply (x : X) : f.shift k x = f x := rfl

theorem unshift_h (a) :
    Y.unshift k ((f.shift k).onCohomology a) = f.onCohomology (X.unshift k a) := by
  obtain ⟨x,dx,rfl⟩ := (X.shift k).cl_surjective a
  rw [(f.shift k).h_cl dx]
  rw [shift_d] at dx
  rw [shift_apply,unshift_cl X k dx,f.h_cl dx,unshift_cl Y k (f.dx dx)]

theorem shift_injective (n : ℤ) : (f.shift k).InjectiveAt n ↔ f.InjectiveAt (n-k) := by
  simp only [InjectiveAt,shift_classHasDegree]
  rw [← (X.unshift k).forall_congr_right]
  simp [← unshift_h]

theorem shift_surjective (n : ℤ) : (f.shift k).SurjectiveAt n ↔ f.SurjectiveAt (n-k) := by
  simp only [SurjectiveAt,shift_classHasDegree]
  rw [← (Y.unshift k).forall_congr_right]
  simp [← (X.unshift k).exists_congr_right, ← unshift_h]

theorem shift_iso : (f.shift k).QuasiIso ↔ f.QuasiIso := by
  simp only [QuasiIso,shift_injective,shift_surjective]
  exact ⟨fun h n => by simpa using h (n+k),fun h _ => h _⟩

end RationalComplex.Hom

namespace Presheaf

variable {T : Type*} [TopologicalSpace T] (F : Presheaf T)

@[implicit_reducible] def shift (k : ℤ) : Presheaf T where
  sections U := (F U).shift k
  res e := (F.res e).shift k
  self := F.self
  trans := F.trans

variable {F}

theorem BoundedBelow.shift (hf : F.BoundedBelow) (k : ℤ) : (F.shift k).BoundedBelow :=
  let ⟨m,hm⟩ := hf
  ⟨m+k,fun U i hi => ((F U).shift_vanishes k i).mpr (hm U _ (by omega))⟩

theorem Flabby.shift (hf : F.Flabby) (k : ℤ) : (F.shift k).Flabby where
  surj := hf.surj
  ext := hf.ext
  glue := hf.glue

def Map.shift {G : Presheaf T} (f : F.Map G) (k : ℤ) : (F.shift k).Map (G.shift k) where
  onSections U := (f U).shift k
  comm := f.comm

end Presheaf
end Yamabe.Cohomology.AlexanderSpanier

end

end

end OAI
