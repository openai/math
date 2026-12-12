module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.ExteriorTop
public import OAI.NumberTheory.Transcendence.Geo.ModSh.IHom
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Wedge.Contract

/-! # Contraction operators in exterior powers of sheaves -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X}

@[simp]
theorem wedgeLeft_stalk (n : ℕ) (x : X) :
    M.wedgeLeft n x = Wedge.prepend (R := R x) (M := M x) n := rfl

lemma contract_apply_regAt {η : ∀ y, M y →ₗ[R y] R y}
    (hη : ∀ s, M.RegAt x s → R.RegAt x (fun y ↦ η y (s y))) {n : ℕ}
    {v} (hv : (M.exterior (n+1)).RegAt x v) :
    (M.exterior n).RegAt x (fun y ↦ Wedge.contract n (η y) (v y)) := by
  induction n with
  | zero =>
    apply exterior_apply_regAt (M.exterior _) (fun y ↦ Wedge.contract _ (η y)) _ hv
    intro w hw
    simp only [Wedge.wedge_eq_prepend, Wedge.contract_prepend_zero]
    exact (hη _ (hw 0)).smul (regAt_wedge M (v := Fin.tail w) fun i ↦ hw _)
  | succ n ih =>
    apply exterior_apply_regAt (M.exterior _) (fun y ↦ Wedge.contract _ (η y)) _ hv
    intro w hw
    simp only [Wedge.wedge_eq_prepend (n := n+1), Wedge.contract_prepend]
    have h := regAt_wedge M (v := Fin.tail w) fun i ↦ hw _
    exact ((hη _ (hw 0)).smul h).sub ((M.wedgeLeft _).good.regAt (hw 0) (ih h))

def Hom.contract (η : M.Hom R.self) (n : ℕ) :
    (M.exterior (n+1)).Hom (M.exterior n) where
  stalk x := Wedge.contract n (η x)
  good := Sheets.map_of_regAt fun _ _ ↦ contract_apply_regAt (fun _ ↦ η.regAt)

@[simp] theorem Hom.contract_stalk (η : M.Hom R.self) (n : ℕ) (x) :
    η.contract n x = Wedge.contract n (η x) := rfl

theorem ShortExact.exists_residue {f : M.Hom N} {η : N.Hom R.self}
    (h : ShortExact f η) (n : ℕ) :
    ∃ res : (N.exterior (n+1)).Hom (M.exterior n),
      ShortExact (f.exterior (n+1)) res ∧
      (f.exterior n).comp res = η.contract n := by
  choose r i j e s c using fun x ↦ Wedge.exists_residue (h.inj x) (h.exact x) (h.surj x) n
  refine ⟨⟨r, Sheets.map_of_regAt fun x v hv ↦ ?_⟩, ⟨j,e,s⟩, Hom.ext <| funext fun x ↦ LinearMap.ext (c x)⟩
  refine Sheets.regAt_reflect (f := fun y w ↦ f.exterior n y w)
    (fun _ h ↦ (f.exterior n).regAt h) (.of_forall i) ?_
  simp only [Hom.exterior_stalk,c]
  exact (η.contract n).regAt hv

namespace VB

theorem generates_ihom (h : M.VB) (N : ModSh R) :
    (h.fp.ihom N).Generates ((h.fp.ihom R.self).sheets.prod N.sheets)
      (fun x v ↦ (show M x →ₗ[R x] R x from v.1).smulRight v.2) where
  good := Sheets.map_of_regAt fun x _ hv ↦ h.fp.regAt_ihom_iff.mpr fun _ hs ↦
    (h.fp.regAt_ihom_iff.mp ((Sheets.map_fst ..).regAt hv) _ hs).smul
      ((Sheets.map_snd ..).regAt hv)
  span x := by
    apply eq_top_iff.mpr
    have := (h x).free
    have := (h x).finite
    let b := Module.Free.chooseBasis (R x) (M x)
    rintro (f : M x →ₗ[R x] N x) _
    rw [Wedge.hom_eq_sum_smulRight b f]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨(_, _), rfl⟩

/-- Contraction of the Hom bundle. -/
def contractHom (h : M.VB) (n : ℕ) (f : N.Hom M) :
    (h.fp.ihom (N.exterior (n+1))).Hom (N.exterior n) :=
  letI := fun x ↦ (h x).free
  letI := fun x ↦ (h x).finite
  { stalk := fun x ↦ Wedge.contractHom n (f x)
    good := ((h.generates_ihom _).map_iff (N.exterior n) _).mpr <| Sheets.map_of_regAt fun x _ hv ↦ by
      simp only [Wedge.contractHom_smulRight]
      refine contract_apply_regAt (M := N) ?_ ((Sheets.map_snd ..).regAt hv)
      exact fun _ hs ↦ h.fp.regAt_ihom_iff.mp ((Sheets.map_fst ..).regAt hv) _ (f.regAt hs) }

@[simp]
lemma contractHom_stalk (h : M.VB) (n : ℕ) (f : N.Hom M) (x : X) :
    letI := (h x).free
    letI := (h x).finite
    h.contractHom n f x = Wedge.contractHom n (f x) := rfl

end VB
end OAI.NumberTheory.Transcendence.ModSh
