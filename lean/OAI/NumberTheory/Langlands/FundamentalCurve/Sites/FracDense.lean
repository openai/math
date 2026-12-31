module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Generation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.RegDense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffBC

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open PrimeSpectrum

variable {k : Type} [CommRing k]

theorem IsFlatMap.regular {S T : Aff k} {p : S ⟶ T} (h : IsFlatMap p)
    {d : T.unop} (hd : IsRegular d) : IsRegular (coeff p d) := by
  let := affAlg p
  have : Module.Flat T.unop S.unop := h
  rw [← isLeftRegular_iff_isRegular]
  exact IsSMulRegular.of_flat (S := S.unop) hd.left

theorem Reg.basic_pull_bc {S T : Aff k} (p : S ⟶ T) (d : T.unop)
    {V : affOpen S} (h : V = preimage p (basicOpen d)) :
    CoeffBC (coeff p).toRingHom (Reg.pull p h.le) := by
  have : IsLocalization.Away ((coeff p).toRingHom d) (Reg V) := by
    rw [h, preimage_basicOpen]
    exact inferInstanceAs (IsLocalization.Away (coeff p d) (Reg (basicOpen (coeff p d))))
  apply CoeffBC.localization _ _ _ d
  exact RingHom.ext (fun _ => Reg.map_algebraMap _ _ _)

variable {D : Display k} {X Y : D.Test}

namespace Display.Patch
variable (U : D.Patch)

theorem pull_open {V : affOpen X.base} (h : V ≤ U.on X) (f : Y ⟶ X) :
    preimage (baseMap f) V ≤ U.on Y :=
  (preim_mono _ h).trans (U.map f).le


theorem pull_basic {d : X.base.unop} (h : basicOpen d ≤ U.on X) (f : Y ⟶ X) :
    basicOpen (coeff (baseMap f) d) ≤ U.on Y := by
  rw [← preimage_basicOpen]
  exact U.pull_open h f

theorem pull_on_res {V : affOpen X.base} (h : V ≤ U.on X) (f : Y ⟶ X)
    {W : affOpen Y.base} (hw : W ≤ preimage (baseMap f) V) (x : U.sections X) :
    Reg.pull (baseMap f) hw (Reg.res h x) =
      Reg.res (hw.trans (U.pull_open h f)) (U.pull f x) := by
  unfold pull Reg.pull
  erw [Reg.map_res, Reg.res_map]

theorem res_mem_expand {V : affOpen X.base} (h : V ≤ U.on X) (f : Y ⟶ X)
    {W : affOpen Y.base} (hw : W ≤ preimage (baseMap f) V)
    {M : U.At X} {y} (hy : y ∈ U.extend f M) :
    Reg.res (hw.trans (U.pull_open h f)) y ∈ expand Y.base.unop (Reg.pull (baseMap f) hw)
      (M.map (Reg.res h).toLinearMap) := by
  let N := expand Y.base.unop (Reg.pull (baseMap f) hw) (M.map (Reg.res h).toLinearMap)
  suffices U.extend f M ≤ N.comap (Reg.res (hw.trans (U.pull_open h f))).toLinearMap from
    this hy
  apply U.extend_le.mpr
  intro x hx
  change Reg.res _ _ ∈ N
  rw [← U.pull_on_res h f hw]
  exact mem_expand _ _ (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)

/-- On the given test the patch contains a principal open defined by a nonzerodivisor. -/
def HasDense (X : D.Test) : Prop :=
  ∃ d : X.base.unop, IsRegular d ∧ basicOpen d ≤ U.on X

variable {U}

theorem HasDense.pull (h : U.HasDense X) (f : Y ⟶ X) (hf : IsFlatMap (baseMap f)) :
    U.HasDense Y := by
  obtain ⟨d, hd, hd'⟩ := h
  exact ⟨_, hf.regular hd, U.pull_basic hd' f⟩

theorem HasDense.injective (h : U.HasDense X) :
    Function.Injective (algebraMap X.base.unop (U.sections X)) := by
  obtain ⟨_, hd, hd'⟩ := h
  exact Reg.algebraMap_injective hd hd'

variable [IsSite D]

theorem exists_res_eq_of_locally {M : U.At X} {x : U.sections X}
    (hx : Locally X (fun _ f => U.pull f x ∈ U.extend f M))
    {d : X.base.unop} (h : basicOpen d ≤ U.on X) :
    ∃ y ∈ M, Reg.res h y = Reg.res h x := by
  let N := M.map (Reg.res h).toLinearMap
  suffices Reg.res h x ∈ N from Submodule.mem_map.mp this
  obtain ⟨c, hc⟩ := hx.vcover
  rw [mem_iff_colon_top]
  apply c.covering.joint.ideal_top
  intro i
  have he := (Reg.basic_pull_bc (baseMap (c.f i)) d rfl).mem_expand
    (c.vflat i).flat N (Reg.res h x)
  apply he.mp
  rw [U.pull_on_res h (c.f i)]
  exact U.res_mem_expand h _ _ (hc i)

theorem exists_res_eq_of_loc {M : U.At Y} {x : U.sections X} {f : X ⟶ Y}
    (hx : x ∈ U.loc f M) {d : X.base.unop} (h : basicOpen d ≤ U.on X) :
    ∃ y ∈ U.extend f M, Reg.res h y = Reg.res h x := by
  apply exists_res_eq_of_locally _ h
  simp only [U.extend_extend]
  exact hx

theorem HasDense.of_locally (hd : U.HasDense X) {M : U.At X} {x : U.sections X}
    (hx : Locally X (fun _ f => U.pull f x ∈ U.extend f M)) : x ∈ M := by
  obtain ⟨_, hr, h⟩ := hd
  obtain ⟨_, hy, e⟩ := exists_res_eq_of_locally hx h
  rwa [← Reg.res_injective_basic hr h e]

theorem HasDense.loc_eq (hd : U.HasDense X) (f : X ⟶ Y) (M : U.At Y) :
    U.loc f M = U.extend f M := by
  refine le_antisymm (fun _ hx => hd.of_locally ?_) (U.extend_le_loc _ _)
  simp only [U.extend_extend]
  exact hx

end Display.Patch

variable [IsSite D] {U : D.Patch}

theorem Frac.Generated.on_dense {I : Frac U} {M : U.At Y} (h : I.Generated M)
    (hd : U.HasDense X) (f : X ⟶ Y) :
    I.on X = U.extend f M := (h.on_eq f).trans (hd.loc_eq f M)

theorem Frac.Generated.eq_dense {I : Frac U} {M : U.At X} (h : I.Generated M)
    (hd : U.HasDense X) :
    I.on X = M := (h.on_dense hd (𝟙 X)).trans (U.extend_id M)

theorem Display.Eqn.frac_on_dense (I : D.Eqn) (hd : U.HasDense X) :
    (I.frac U).on X = I.raw U X :=
  (I.frac_generated U X).eq_dense hd

theorem Frac.one_on_dense (hd : U.HasDense X) : (1 : Frac U).on X = 1 := by
  rw [← Display.Eqn.frac_one, Display.Eqn.frac_on_dense _ hd, Display.Eqn.raw_one]
  rfl

theorem Display.Eqn.exists_res_of_frac {I : D.Eqn} {x : U.sections X}
    (hx : x ∈ (I.frac U).on X) {d : X.base.unop} (h : basicOpen d ≤ U.on X) :
    ∃ a ∈ I.on X, algebraMap _ _ a = Reg.res h x := by
  have hl : Locally X (fun _ f => U.pull f x ∈ U.extend f (I.raw U X)) := by
    simp only [I.extend_raw]
    exact hx
  obtain ⟨y, hy, e⟩ := Display.Patch.exists_res_eq_of_locally hl h
  obtain ⟨a, ha, rfl⟩ := Display.Eqn.mem_raw.mp hy
  exact ⟨a, ha, by simpa using e⟩

theorem Frac.exists_res_of_one {x : U.sections X} (hx : x ∈ (1 : Frac U).on X)
    {d : X.base.unop} (h : basicOpen d ≤ U.on X) :
    ∃ a : X.base.unop, algebraMap _ _ a = Reg.res h x := by
  rw [← Display.Eqn.frac_one] at hx
  obtain ⟨a, _, ha⟩ := Display.Eqn.exists_res_of_frac hx h
  exact ⟨a, ha⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
