module

public import OAI.NumberTheory.Langlands.Param.FixedParam
public import OAI.NumberTheory.Langlands.ContinuousMonoidHom
import OAI.NumberTheory.Langlands.FRep.DenseRange
import OAI.NumberTheory.Langlands.Param.FactorMap
import OAI.NumberTheory.Langlands.FRep.Desc
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.FRep.FixedHom

/-!
# Restriction, kernels and fixed spaces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (P Q : Param G) (f : H →ₜ* G) (S : Subgroup G)

theorem comp_monotone : Monotone (fun A : Param G => A.comp f) := by
  rintro A B ⟨C, rfl⟩
  exact ⟨_, comp_add ..⟩

@[simp] theorem comp_eq_zero : P.comp f = 0 ↔ P = 0 := by
  rw [← dim_eq_zero_iff, dim_comp, dim_eq_zero_iff]

theorem simple_comp_iff_rep :
    (P.comp f).Simple ↔ (P.rep.comp f.toMonoidHom).Simple :=
  simple_iff_of_char _ (by funext; simp)

theorem simple_of_comp (h : (P.comp f).Simple) : P.Simple :=
  FRep.simple_of_comp ((P.simple_comp_iff_rep f).mp h)

theorem rep_comp_of_semisimple (h : (P.rep.comp f.toMonoidHom).Semisimple) :
    (P.comp f).rep.Iso (P.rep.comp f.toMonoidHom) :=
  rep_iso _ h (by funext; simp)

theorem rep_comp_of_finiteIndex [f.toMonoidHom.range.FiniteIndex] :
    (P.comp f).rep.Iso (P.rep.comp f.toMonoidHom) :=
  rep_comp_of_semisimple _ _
    ((FRep.semisimple_comp_iff_of_finiteIndex _ _).mpr P.semisimple_rep)

theorem homDim_le_comp : P.homDim Q ≤ (P.comp f).homDim (Q.comp f) := by
  induction P using simple_induction with
  | zero => simp
  | add A B ha hb => simpa using add_le_add ha hb
  | simple A ha =>
    induction Q using simple_induction with
    | zero => simp
    | add B C hb hc => simpa using add_le_add hb hc
    | simple B hb =>
      classical
      rw [ha.homDim hb]
      split
      · subst B
        exact (homDim_self_pos_iff _).mpr (mt (comp_eq_zero _ _).mp ha.ne_zero)
      · exact Nat.zero_le _

section DenseRange
variable (hf : DenseRange f)
include hf

theorem rep_comp_of_denseRange :
    (P.comp f).rep.Iso (P.rep.comp f.toMonoidHom) :=
  P.rep_comp_of_semisimple f
    (P.semisimple_rep.comp_of_denseRange P.isContinuous_rep hf)

theorem simple_comp_of_denseRange : (P.comp f).Simple ↔ P.Simple :=
  (P.simple_comp_iff_rep f).trans (P.isContinuous_rep.simple_comp_iff hf)

theorem factors_comp_of_denseRange :
    (P.comp f).factors = P.factors.map (·.comp f) :=
  factors_map (compHom f) (fun A => (A.simple_comp_of_denseRange f hf).mpr) P

theorem mult_comp_of_denseRange :
    (P.comp f).mult (Q.comp f) = P.mult Q :=
  mult_map (compHom f) (fun A => (A.simple_comp_of_denseRange f hf).mpr)
    (comp_injective_of_denseRange f hf) P Q

theorem homDim_comp_of_denseRange :
    (P.comp f).homDim (Q.comp f) = P.homDim Q :=
  homDim_map (compHom f) (fun A => (A.simple_comp_of_denseRange f hf).mpr)
    (comp_injective_of_denseRange f hf) P Q

theorem comp_le_comp_of_denseRange :
    P.comp f ≤ Q.comp f ↔ P ≤ Q :=
  le_map_iff (compHom f) (fun A => (A.simple_comp_of_denseRange f hf).mpr)
    (comp_injective_of_denseRange f hf) P Q

end DenseRange

section Normal
variable [S.Normal]

theorem rep_comp_subtype :
    (P.comp S.subtypeₜ).rep.Iso (P.rep.comp S.subtype) :=
  P.rep_comp_of_semisimple _ (P.semisimple_rep.res_normal S)

theorem fixedDim_eq_homDim :
    P.fixedDim S = (1 : Param S).homDim (P.comp S.subtypeₜ) :=
  (P.rep.fixedDim_eq_homDim S).trans (rep_one.homDim (P.rep_comp_subtype S)).symm

theorem trivialOn_iff_comp :
    P.TrivialOn S ↔ P.comp S.subtypeₜ = P.dim := by
  rw [← fixedDim_eq_dim, P.fixedDim_eq_homDim, ← fixedDim_top,
    show P.dim = (P.comp S.subtypeₜ).dim from (dim_comp ..).symm, fixedDim_eq_dim,
    trivialOn_top]

theorem trivialOn_iff_char :
    P.TrivialOn S ↔ ∀ g ∈ S, P.char g = P.dim := by
  refine ⟨fun hp _ hg => hp.char hg, fun h => (trivialOn_iff_comp ..).mpr ?_⟩
  ext g
  simp [Subgroup.subtypeₜ, h g g.property]

end Normal

/-! ### Kernel test -/

/-- The kernel of the semisimple representative. -/
def ker : Subgroup G := P.rep.ρ.ker

instance : P.ker.Normal := by unfold ker; infer_instance

theorem trivialOn_ker : P.TrivialOn P.ker := le_rfl

theorem le_ker : S ≤ P.ker ↔ P.TrivialOn S := Iff.rfl

/-- Translation test for the kernel. -/
theorem mem_ker_iff (g : G) :
    g ∈ P.ker ↔ ∀ x, P.char (g * x) = P.char x := by
  refine ⟨fun hg => P.trivialOn_ker.char_mul hg, fun h => ?_⟩
  let S : Subgroup G :=
    { carrier := {g | ∀ x, P.char (g * x) = P.char x}
      one_mem' := fun x => by rw [one_mul]
      mul_mem' := fun ha hb x => by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha x => by simpa using (ha (a⁻¹ * x)).symm }
  have : S.Normal :=
    ⟨fun a ha b x => by
      rw [mul_assoc, mul_assoc, P.char_mul_comm b, mul_assoc a, ha,
        P.char_mul_comm _ b, mul_inv_cancel_left]⟩
  have : P.TrivialOn S := (P.trivialOn_iff_char S).mpr (fun a ha => by simpa using ha 1)
  exact this (show g ∈ S from h)

theorem trivialOn_iff_char_mul :
    P.TrivialOn S ↔ ∀ g ∈ S, ∀ x, P.char (g * x) = P.char x :=
  ⟨fun hp _ hg => hp.char_mul hg, fun h g hg => (P.mem_ker_iff g).mpr (h g hg)⟩

@[simp] theorem ker_add : (P + Q).ker = P.ker ⊓ Q.ker :=
  eq_of_forall_le_iff fun _ => by rw [le_inf_iff, le_ker, le_ker, le_ker, trivialOn_add]

theorem comap_ker_le : P.ker.comap f ≤ (P.comp f).ker := by
  intro g hg
  rw [mem_ker_iff]
  intro x
  rw [char_comp, char_comp, map_mul]
  exact P.trivialOn_ker.char_mul hg _

theorem ker_eq_of_iso (X : FRep ℂ G) (e : P.rep.Iso X) : P.ker = X.ρ.ker := by
  apply eq_of_forall_le_iff
  intro S
  rw [ker, ← FRep.fixedDim_eq_dim, ← FRep.fixedDim_eq_dim, e.fixedDim, e.dim]

theorem ker_comp_of_denseRange (hf : DenseRange f) :
    (P.comp f).ker = P.ker.comap f :=
  ker_eq_of_iso _ _ (P.rep_comp_of_denseRange f hf)

theorem trivialOn_comp_ker : (P.comp f).TrivialOn f.toMonoidHom.ker :=
  (Subgroup.ker_le_comap _ _).trans (P.comap_ker_le f)

@[simp] theorem ker_line (χ : G →ₜ* ℂ) : (line χ).ker = χ.toMonoidHom.ker := by
  ext g
  rw [mem_ker_iff]
  change (∀ x, χ (g * x) = χ x) ↔ χ g = 1
  exact ⟨fun h => by simpa using h 1, fun h _ => by rw [map_mul, h, one_mul]⟩

@[simp] theorem trivialOn_line (χ : G →ₜ* ℂ) :
    (line χ).TrivialOn S ↔ S ≤ χ.toMonoidHom.ker := by
  rw [← le_ker, ker_line]

theorem _root_.OAI.NumberTheory.Langlands.FRep.ker_le_ker_toParam {X : FRep ℂ G} (hc : X.IsContinuous) :
    X.ρ.ker ≤ (X.toParam hc).ker := by
  intro g hg
  rw [mem_ker_iff]
  intro x
  exact congrArg (LinearMap.trace ℂ X) (show X.ρ (g * x) = X.ρ x from by
    rw [map_mul, show X.ρ g = 1 from hg, one_mul])

namespace TrivialOn
variable {P Q S}

theorem comp (hp : P.TrivialOn S) : (P.comp f).TrivialOn (S.comap f) :=
  (Subgroup.comap_mono hp).trans (P.comap_ker_le f)

theorem comp_of_map_le (hp : P.TrivialOn S) {T : Subgroup H} (ht : T.map f ≤ S) :
    (P.comp f).TrivialOn T :=
  (hp.comp f).mono (Subgroup.map_le_iff_le_comap.mp ht)

theorem mul (hp : P.TrivialOn S) (hq : Q.TrivialOn S) :
    (P * Q).TrivialOn S := by
  rw [trivialOn_iff_char_mul]
  intro g hg x
  simp [hp.char_mul hg, hq.char_mul hg]

theorem dual [ContinuousInv G] (hp : P.TrivialOn S) : P.dual.TrivialOn S := by
  rw [trivialOn_iff_char_mul]
  intro g hg x
  rw [char_dual, char_dual, mul_inv_rev, char_mul_comm, hp.char_mul (S.inv_mem hg)]

theorem comp_subtype (hp : P.TrivialOn S) : P.comp S.subtypeₜ = P.dim := by
  ext g
  simp [Subgroup.subtypeₜ, hp.char g.property]

end TrivialOn

@[simp] theorem trivialOn_dual [ContinuousInv G] :
    P.dual.TrivialOn S ↔ P.TrivialOn S :=
  ⟨fun h => P.dual_dual ▸ h.dual, TrivialOn.dual⟩

@[simp] theorem ker_dual [ContinuousInv G] : P.dual.ker = P.ker :=
  eq_of_forall_le_iff fun _ => trivialOn_dual ..

@[simp] theorem trivialOn_multiset_sum (s : Multiset (Param G)) :
    s.sum.TrivialOn S ↔ ∀ A ∈ s, A.TrivialOn S := by
  induction s using Multiset.induction_on <;> simp [*]

@[simp] theorem trivialOn_sum {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    (∑ i ∈ s, p i).TrivialOn S ↔ ∀ i ∈ s, (p i).TrivialOn S := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem trivialOn_nsmul (n : ℕ) :
    (n • P).TrivialOn S ↔ n = 0 ∨ P.TrivialOn S := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, trivialOn_add, ih]; simp; exact Or.inr

/-! ### Computing fixed spaces -/

variable [S.Normal] (T : Subgroup H) [T.Normal]

theorem fixed_eq_of_le (hle : Q ≤ P) (ht : Q.TrivialOn S)
    (hd : P.fixedDim S = Q.dim) : P.fixed S = Q :=
  (eq_of_le_of_dim_le ((le_fixed ..).mpr ⟨hle, ht⟩) (by simp [hd])).symm

theorem fixedDim_comp (h : T.map f = S) : (P.comp f).fixedDim T = P.fixedDim S := by
  let u : T →ₜ* S := (f.comp T.subtypeₜ).codRestrict S (fun g =>
    h ▸ Subgroup.mem_map.mpr ⟨g, g.property, rfl⟩)
  have hu : Function.Surjective u := by
    rintro ⟨g, hg⟩
    obtain ⟨t, ht, rfl⟩ := Subgroup.mem_map.mp (show g ∈ T.map f from h.symm ▸ hg)
    exact ⟨⟨t, ht⟩, rfl⟩
  rw [fixedDim_eq_homDim, P.fixedDim_eq_homDim]
  exact homDim_comp_of_denseRange (1 : Param S) (P.comp S.subtypeₜ) u hu.denseRange

theorem fixed_comp (h : T.map f = S) :
    (P.comp f).fixed T = (P.fixed S).comp f :=
  fixed_eq_of_le _ _ _ (comp_monotone f (P.fixed_le S))
    ((P.trivialOn_fixed S).comp_of_map_le f h.le)
    (by rw [dim_comp, dim_fixed, P.fixedDim_comp f S T h])

theorem trivialOn_comp (h : T.map f = S) :
    (P.comp f).TrivialOn T ↔ P.TrivialOn S := by
  rw [← fixedDim_eq_dim, ← P.fixedDim_eq_dim, P.fixedDim_comp f S T h, dim_comp]

@[simp] theorem fixed_dual [ContinuousInv G] : P.dual.fixed S = (P.fixed S).dual := by
  have hd (A : Param G) : (A.fixed S).dual ≤ A.dual.fixed S :=
    (le_fixed ..).mpr ⟨(dual_le_dual ..).mpr (A.fixed_le S), (A.trivialOn_fixed S).dual⟩
  refine le_antisymm ?_ (hd P)
  rw [← dual_le_dual, dual_dual]
  simpa using hd P.dual

@[simp] theorem fixedDim_dual [ContinuousInv G] : P.dual.fixedDim S = P.fixedDim S := by
  rw [← dim_fixed, fixed_dual, dim_dual, dim_fixed]

theorem fixed_mul_le : P.fixed S * Q.fixed S ≤ (P * Q).fixed S :=
  (le_fixed ..).mpr ⟨mul_le_mul' (P.fixed_le S) (Q.fixed_le S),
    (P.trivialOn_fixed S).mul (Q.trivialOn_fixed S)⟩

variable {P S}

theorem TrivialOn.fixedDim_mul (hp : P.TrivialOn S) :
    (P * Q).fixedDim S = P.dim * Q.fixedDim S := by
  rw [fixedDim_eq_homDim, comp_mul, hp.comp_subtype, ← nsmul_eq_mul, homDim_nsmul_right,
    fixedDim_eq_homDim]

theorem TrivialOn.fixed_mul (hp : P.TrivialOn S) :
    (P * Q).fixed S = P * Q.fixed S := by
  symm
  apply eq_of_le_of_dim_le
  · simpa only [hp.fixed] using P.fixed_mul_le Q S
  · simp [hp.fixedDim_mul]

theorem TrivialOn.trivialOn_mul (hp : P.TrivialOn S) (hne : P ≠ 0) :
    (P * Q).TrivialOn S ↔ Q.TrivialOn S := by
  rw [← fixedDim_eq_dim, ← fixedDim_eq_dim, hp.fixedDim_mul, dim_mul,
    mul_right_inj' ((P.dim_pos_iff.mpr hne).ne')]

/-! ### Descent -/

open Topology

theorem exists_comp_iff (hf : IsQuotientMap f) (R : Param H) :
    (∃ A : Param G, A.comp f = R) ↔ R.TrivialOn f.toMonoidHom.ker := by
  constructor
  · rintro ⟨A, rfl⟩
    exact trivialOn_comp_ker ..
  · intro h
    refine ⟨(R.rep.desc f.toMonoidHom hf.surjective h).toParam
      (R.isContinuous_rep.desc _ hf h), ?_⟩
    apply ext
    apply Eq.trans _ R.char_rep
    have hc := congrArg FRep.char (R.rep.comp_desc f.toMonoidHom hf.surjective h)
    exact hc

/-- Descend along a quotient. -/
@[no_expose] def desc (R : Param H) (hf : IsQuotientMap f)
    (h : R.TrivialOn f.toMonoidHom.ker) : Param G :=
  ((exists_comp_iff f hf R).mpr h).choose

@[simp] theorem comp_desc (R : Param H) (hf : IsQuotientMap f)
    (h : R.TrivialOn f.toMonoidHom.ker) : (R.desc f hf h).comp f = R :=
  ((exists_comp_iff f hf R).mpr h).choose_spec

end OAI.NumberTheory.Langlands.Param
