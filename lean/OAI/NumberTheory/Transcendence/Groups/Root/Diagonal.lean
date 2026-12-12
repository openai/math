module

public import OAI.NumberTheory.Transcendence.Groups.Root.Integrate
public import OAI.NumberTheory.Transcendence.Groups.Root.Separation
import OAI.NumberTheory.Transcendence.Groups.WeightedBasis

/-!
# Diagonal separator

We reduce the key to a pure Lie representation existence statement on
connected reductive groups. Any Lie representation with suitable weights
will produce the separating cover.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

/-- Complex numbers that are integers. -/
abbrev ints : AddSubgroup ℂ := (Int.castAddHom ℂ).range

variable {m : Type} [Fintype m] [DecidableEq m]

abbrev into (hle : T ≤ L) : lieOf T →ₗ⁅ℂ⁆ lieOf L :=
  LieSubalgebra.inclusion (lieOf_mono hle)

/-- A Lie representation diagonal on T with weights mutually congruent
mod ℤ on cocharacters, separating D and x. -/
structure GoodWeights (hle : T ≤ L) (D : AddSubgroup (cocharacters T)) (x : cocharacters T)
    (ρ : lieOf L →ₗ⁅ℂ⁆ Matrix m m ℂ) (w : m → Module.Dual ℂ (lieOf T)) : Prop where
  diag (y) : ρ (into hle y) = diagonal fun i => w i y
  congruent (i j) (y : cocharacters T) : w i (incl y) - w j (incl y) ∈ ints
  integral (y) : y ∈ D → ∀ i, w i (incl y) ∈ ints
  separates (i) : w i (incl x) ∉ ints
  denom (y : cocharacters T) : ∃ d : ℤ, d ≠ 0 ∧ ∀ i, w i (incl (d • y)) ∈ ints

class LieSeparator : Prop extends RootBasics where
  witness {n : Type} [Fintype n] [DecidableEq n] {L T : Subgroup (GL n ℂ)} (b : Base L T)
    (D : AddSubgroup (cocharacters T)) (hle : corootLattice L T ≤ D)
    (x : cocharacters T) (hx : x ∉ D) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (_ : Nonempty m)
      (ρ : lieOf L →ₗ⁅ℂ⁆ Matrix m m ℂ) (w : m → Module.Dual ℂ (lieOf T)),
      GoodWeights b.torus.le D x ρ w

lemma diag_integral {a : m → ℂ} (ha : ∀ i, a i ∈ ints) :
    ∃ g : ℂˣ →* GL m ℂ, Regular g ∧ cocharDeriv g = diagonal a := by
  choose z hz using (show ∀ i, ∃ k : ℤ, (k:ℂ) = a i from ha)
  have hr : Regular (weightDiag z (R := ℂ)) := by
    rw [regular_units_hom_iff, regular_matrix_iff]
    intro i j
    simp_rw [weightDiag_val]
    obtain rfl|h := eq_or_ne i j
    · simp_rw [diagonal_apply_eq]
      exact (regular_id'.zpow _).units_val
    · simp_rw [diagonal_apply_ne _ h]
      exact regular_const
  refine ⟨_, hr, ?_⟩
  ext i j
  have h := cocharDeriv_mulVec_of_char _ hr (Pi.single j 1) (z j) (fun t => by
    ext k
    simp [weightDiag_val,mulVec_single,Pi.single_apply])
  rw [hz] at h
  have hh := congrFun h i
  obtain rfl|hne := eq_or_ne i j
  · simpa [mulVec_single] using hh
  · simpa [mulVec_single,hne] using hh

lemma diag_nonintegral {a : m → ℂ} [Nonempty m]
    (ha : ∀ i, a i ∉ ints) (g : ℂˣ →* GL m ℂ) (hr : Regular g) :
    cocharDeriv g ≠ diagonal a := by
  intro e
  obtain ⟨b,w,h⟩ := hr.coeff_toRep.exists_basis_cochar (Pi.basisFun ℂ m)
  obtain ⟨i⟩ := ‹Nonempty m›
  have hv := cocharDeriv_mulVec_of_mem_cocharWeight g hr (h i)
  rw [e] at hv
  apply b.ne_zero i
  ext j
  by_contra hn
  apply ha j
  exact ⟨w i,mul_right_cancel₀ hn (by simpa [mulVec_diagonal] using congrFun hv.symm j)⟩

section

variable [TorusTheory]

lemma GoodWeights.full (b : Base L T) {D x} {ρ : lieOf L →ₗ⁅ℂ⁆ Matrix m m ℂ} {w}
    (h : GoodWeights b.torus.le D x ρ w) :
    FullGraph ρ := by
  intro M ht hn
  have hall : ∀ y, into b.torus.le y ∈ M := by
    suffices Submodule.span ℂ (Set.range incl) ≤ M.comap (into b.torus.le).toLinearMap from
      fun y => this ((incl_span b.torus.toIsTorus).ge Submodule.mem_top)
    rw [Submodule.span_le]
    rintro _ ⟨y,rfl⟩
    change into _ _ ∈ M
    obtain ⟨d,hd,hi⟩ := h.denom y
    let z := d • y
    obtain ⟨f,hf,he⟩ := IsCochar.exists_of_mem b.torus.toIsTorus z
    have hf' := hf.mono b.torus.le
    have he' : cocharLie hf'.restrict hf'.regular_restrict = into b.torus.le (incl z) := by
      apply Subtype.ext
      rw [coe_cocharLie]; exact he
    obtain ⟨g,hg,hgd⟩ := diag_integral hi
    have hmem := ht _ hf'.regular_restrict g hg (by rw [he',h.diag]; exact hgd)
    rw [he', map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at hmem
    exact (M.smul_mem_iff (Int.cast_ne_zero (α := ℂ) |>.mpr hd)).mp hmem
  rw [← iSup_adjWeight b.torus.toIsTorus b.torus.le]
  refine iSup_le fun χ e he => ?_
  rw [mem_adjWeight] at he
  by_cases he0 : e = 0
  · rw [he0]; exact M.zero_mem
  have hne : e.val ≠ 0 := fun hz => he0 (Subtype.ext hz)
  obtain rfl|hχ := eq_or_ne χ 1
  · exact hall ⟨_, b.weight_one.mp he⟩
  have hr : IsRoot L χ := ⟨hχ,he.regular b.torus.le hne,e.val,hne,he⟩
  apply hn e (b.nilpotent hr he)
  obtain ⟨z,hz⟩ := b.exists_diff_ne_zero hr
  have hd : ⁅into b.torus.le z, e⁆ = diff χ z • e :=
    Subtype.ext (he.act b.torus.le z)
  apply nilpotent_shift (x := ρ (into b.torus.le z)) hz
  rw [← ρ.map_lie,hd,map_smul]

namespace Frame

variable (F : Frame G)

abbrev dp : lieOf G →ₗ⁅ℂ⁆ lieOf F.L := lieMap F.p F.regular_p

lemma dp_into (x) : F.dp (into F.levi.le x) = x := by
  let i := Subgroup.inclusion F.levi.le
  have hi : Regular i := regular_subgroup_inclusion F.levi.le
  have h : F.p.comp i = MonoidHom.id _ := MonoidHom.ext (F.levi.proj_inclusion F.closed)
  have e : lieMap i hi x = into F.levi.le x := Subtype.ext (coe_lieMap_inclusion _ x)
  rw [← e,dp, ← lieMap_comp]
  simp only [h,lieMap_id]

lemma inflate_full {ρ : lieOf F.L →ₗ⁅ℂ⁆ Matrix m m ℂ} (hr : FullGraph ρ) :
    FullGraph (ρ.comp F.dp) := by
  intro M ht hn
  have hall : ⊤ ≤ M.comap (into F.levi.le).toLinearMap := by
    apply hr
    · intro f hf g hg he
      let i := Subgroup.inclusion F.levi.le
      have hic : Regular (i.comp f) := (regular_subgroup_inclusion F.levi.le).comp hf
      have hde : cocharLie (i.comp f) hic = into F.levi.le (cocharLie f hf) := by
        rw [← lieMap_cocharLie i (regular_subgroup_inclusion F.levi.le) f hf]
        exact Subtype.ext (coe_lieMap_inclusion _ _)
      change into _ _ ∈ M
      rw [← hde]
      apply ht _ hic g hg
      rw [hde, LieHom.comp_apply,dp_into,he]
    · intro x hx hx'
      exact hn (into F.levi.le x) hx (by rw [LieHom.comp_apply,dp_into]; exact hx')
  suffices ∀ x, F.dp x = 0 → x ∈ M from by
    intro x _
    have he : into F.levi.le (F.dp x) ∈ M := hall Submodule.mem_top
    exact (M.sub_mem_iff_left he).mp (this _ (by rw [map_sub,F.dp_into,sub_self]))
  intro x hx
  apply hn x _ (by rw [LieHom.comp_apply,hx,map_zero]; exact IsNilpotent.zero)
  have hl := (F.closed.lieAPI.mem_lieOf_ker_iff_lieMap F.p F.regular_p x).mpr hx
  have hle : F.p.ker.map G.subtype ≤ unipotentRadical G := by
    rintro _ ⟨g,hg,rfl⟩
    exact (F.levi.proj_eq_one_iff F.closed g).mp hg
  exact F.closed.theory.radical_closed.lieMore.lie_nilpotent
    F.closed.theory.radical_unipotent (lieOf_mono hle hl)

end Frame

lemma Integration.ad {ρ : lieOf G →ₗ⁅ℂ⁆ Matrix m m ℂ}
    {i : Type} [Fintype i] [DecidableEq i] {H : Subgroup (GL i ℂ)}
    {p : H →* G} {q : H →* GL m ℂ}
    (h : Integration ρ p q) (hg : ZClosed (SetLike.coe G))
    (g : G) (x : lieOf G) :
    ∃ a : GL m ℂ, ρ (lieConj g x) * a.val = a.val * ρ x := by
  obtain ⟨g,rfl⟩ := h.surjective g
  obtain ⟨x,rfl⟩ := h.closed.lieAPI.lieMap_surjective hg p h.regular h.surjective x
  refine ⟨q g,?_⟩
  rw [← lieMap_conj,← h.deriv,← h.deriv,lieMatrixMap_conj,mul_assoc,
    Units.inv_mul,mul_one]

namespace Frame

variable (F : Frame G)
variable {ρ : lieOf F.L →ₗ⁅ℂ⁆ Matrix m m ℂ}
variable {D : AddSubgroup (cocharacters F.T)} {x : cocharacters F.T}
variable {w : m → Module.Dual ℂ (lieOf F.T)}

lemma diag_eq (h : GoodWeights F.torus.le D x ρ w) (y) :
    (ρ.comp F.dp) (into F.le y) = diagonal (fun i => w i y) := by
  change ρ (F.dp (into F.levi.le (into F.torus.le y))) = _
  rw [F.dp_into,h.diag]

variable [Nonempty m]

lemma detect (h : GoodWeights F.torus.le D x ρ w) :
    (∃ (i : Type) (_ : Fintype i) (_ : DecidableEq i)
       (H : Subgroup (GL i ℂ)) (p : H →* G), Isogeny p ∧
       (∀ y ∈ D, ∀ ν, IsCochar F.T ν → cocharDeriv ν = y.val → Lifts p ν) ∧
       (∀ ν, IsCochar F.T ν → cocharDeriv ν = x.val → ¬ Lifts p ν)) ∧
    ∀ y z : cocharacters F.T, y - z = x → ∀ g ∈ G,
      g.val * y.val * (g⁻¹).val ≠ z.val := by
  obtain ⟨H,p,q,hp⟩ := (F.inflate_full (h.full F.base)).integrate F.closed F.connected
  constructor
  · refine ⟨_,_,_,H,p,hp.toIsogeny,?_,?_⟩
    · intro y hy ν hν hd
      have hf := hν.mono F.le
      have he : cocharLie hf.restrict hf.regular_restrict = into F.le (incl y) := by
        apply Subtype.ext
        rw [coe_cocharLie]
        exact hd
      obtain ⟨g,hg,hgd⟩ := diag_integral (h.integral y hy)
      obtain ⟨f,hf',he'⟩ := hp.lifts _ hf.regular_restrict g hg (by rw [he,F.diag_eq h,hgd])
      exact ⟨f,hf',fun t => congrArg Subtype.val (DFunLike.congr_fun he' t)⟩
    · rintro ν - hd ⟨f,hf,he⟩
      have he' : lieMap p hp.regular (cocharLie f hf) = into F.le (incl x) := by
        apply Subtype.ext
        rw [lieMap_cocharLie,coe_cocharLie]
        have he'' : (fun t => ((p.comp f) t).val) = ν := funext he
        rw [he'',hd]; rfl
      apply diag_nonintegral h.separates (q.comp f) (hp.rep.comp hf)
      rw [← lieMatrixMap_cocharLie q hp.rep f hf,hp.deriv,he',F.diag_eq h]
  rintro y z hyz g hg he
  obtain ⟨a,ha⟩ := hp.ad F.closed ⟨g,hg⟩ (into F.le (incl y))
  have he' : lieConj (G := G) ⟨g,hg⟩ (into F.le (incl y)) = into F.le (incl z) := by
    apply Subtype.ext
    rw [coe_lieConj]
    exact he
  rw [he',F.diag_eq h,F.diag_eq h] at ha
  apply a.ne_zero
  ext i j
  change a.val i j = 0
  by_contra hn
  have eq := congrArg (fun b => b i j) ha
  rw [diagonal_mul,mul_diagonal,mul_comm _ (a.val i j)] at eq
  apply h.separates i
  rw [← hyz,map_sub,map_sub,mul_left_cancel₀ hn eq]
  exact h.congruent i j y

end Frame

end

theorem Separation.assemblyStep [LieSeparator] : Separation where
  separate F _ hle _ hx := by
    obtain ⟨_,_,_,_,_,_,h⟩ := LieSeparator.witness F.base _ hle _ hx
    exact F.detect h

end OAI.NumberTheory.Transcendence.Groups.Root
