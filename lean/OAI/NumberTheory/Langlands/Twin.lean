module

public import OAI.NumberTheory.Langlands.Law.Swap.Defect
public import OAI.NumberTheory.Langlands.CopiesIndex
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-! # Two-sided relations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac

variable {A : Ac.{0}} [Abel A] {X Y : A}
local notation "ν" => Length.sb (len A)

theorem single_le (J : Twin X) (s) : single J s ≤ project J s :=
  fun _ hx => ⟨_, hx, bipro.proj_incl_apply ..⟩

theorem ker_proj (X : A) (s : Bool) :
    (bipro.proj (fun _ => X) s).ker = (bipro.incl (fun _ => X) (!s)).range := by
  apply le_antisymm
  · intro x hx
    refine ⟨bipro.proj (fun _ => X) (!s) x,bipro.el_ext (fun i => ?_)⟩
    rcases show i = (!s) ∨ i = s from by cases i <;> cases s <;> simp with h|h
    · rw [h,bipro.proj_incl_apply]
    · rw [h,bipro.proj_incl_apply_ne _ (by simp)]
      exact Eq.symm hx
  · rintro _ ⟨x,rfl⟩
    exact bipro.proj_incl_apply_ne (fun _ => X) (show s ≠ (!s) by simp) x

section
variable [Measured A] (J : Twin X)

theorem mass_project (s) :
    ν (project J s) + ν (single J (!s)) = ν J := by
  rw [← (len A).sb_push_monic (bipro.incl_monic (fun _ => X) (!s)) (single J (!s)), single,
    Mor.push_pull, ← ker_proj]
  exact (len A).sb_push_add _ _

/-- Common length of projection/intersection quotient. -/
def gap : ℝ :=
  (∑ s, ν (project J s)) - ν J

theorem gap_eq (s) :
    gap J = ν (project J s) - ν (single J s) := by
  rw [gap, ← mass_project J (!s), Fintype.sum_bool]
  cases s <;> simp
  ring

end

namespace Twin

section
variable (J : Twin X) (e : Bool → IsoA X Y)

def move : Twin Y := (bipro.iso e).hom.push J

theorem project_move (s) :
    project (move J e) s = (e s).hom.push (project J s) := by
  simp [project, move, ← Mor.seq_push]

theorem single_move (s) :
    single (move J e) s = (e s).hom.push (single J s) := by
  rw [single, move, single, IsoA.push_eq_pull, (e s).push_eq_pull]
  simp [← Mor.seq_pull]

variable [Measured A]

theorem mass_move : ν (move J e) = ν J :=
  (len A).sb_push_monic (bipro.iso e).hom_monic _

theorem gap_move : gap (move J e) = gap J := by
  simp [gap,project_move,mass_move,(len A).sb_push_monic (IsoA.hom_monic _)]

theorem full_move {r} (h : Full J r) : Full (move J e) r := by
  intro s
  rw [mass_move,project_move,(len A).sb_push_monic (IsoA.hom_monic _), ← (len A).iso (e s)]
  exact h s

end

section
variable {I : Type} [Fintype I] (J : I → Twin X)

def grid (I : Type) [Finite I] (X : A) :
    IsoA (copies I (copies Bool X)) (copies Bool (copies I X)) :=
  copies.mix Bool (fun _ => X)

def stack : Twin (copies I X) :=
  (grid I X).hom.push (Sb.prodPi J)

omit [Abel A] in
theorem grid_proj (X : A) (s : Bool) :
    (grid I X).hom ≫ₐ bipro.proj _ s =
      bipro.map (fun _ => bipro.proj (fun _ => X) s) := by
  refine bipro.ext_in fun i => ?_
  simp [grid,copies.mix]
  rw [← bipro.flattenProd_hom_proj (fun _ => X) s i,IsoA.inv_hom_seq]
  rw [show (s,i) = (Equiv.prodComm ..) (i,s) from rfl, bipro.reindex_hom_proj]
  simp

omit [Abel A] in
theorem grid_incl (X : A) (s : Bool) :
    bipro.incl (fun _ => copies I X) s ≫ₐ (grid I X).inv =
      bipro.map (fun _ => bipro.incl (fun _ => X) s) := by
  refine bipro.ext_out fun i => ?_
  simp [grid,copies.mix, ← Mor.seq_assoc]
  rw [← bipro.incl_flattenProd_inv (fun _ => X) s i,
    Mor.seq_assoc _ _ (bipro.flattenProd (fun _ : Bool × I => X)).hom,
    IsoA.inv_hom,Mor.seq_aid, show (s,i) = (Equiv.prodComm ..) (i,s) from rfl, bipro.incl_reindex_inv]
  simp

theorem project_stack (s) :
    project (stack J) s = Sb.prodPi (fun i => project (J i) s) := by
  rw [project,stack, ← Mor.seq_push,grid_proj,bipro.push_prodPi]
  rfl

theorem single_stack (s) :
    single (stack J) s = Sb.prodPi (fun i => single (J i) s) := by
  rw [single,stack,IsoA.push_eq_pull, ← Mor.seq_pull,grid_incl,bipro.pull_prodPi]
  rfl


variable [Measured A]

theorem mass_stack : ν (stack J) = ∑ i, ν (J i) := by
  rw [stack,(len A).sb_push_monic (IsoA.hom_monic _), Length.sb_prodPi]

theorem gap_stack : gap (stack J) = ∑ i, gap (J i) := by
  simp_rw [fun J => gap_eq J false,project_stack,single_stack,
    Length.sb_prodPi, Finset.sum_sub_distrib]

theorem defect_stack (x : Bool → Mor X X) :
    defect (stack J) (bipro.map (fun s => bipro.map (fun _ => x s))) ≤
      ∑ i, defect (J i) (bipro.map x) := by
  apply le_trans (defect_push _ _ (bipro.map (fun _ => bipro.map x)) _ _)
  · rw [defect,bipro.push_prodPi,← Sb.prodPi_sup,
      Length.sb_prodPi,Length.sb_prodPi, ← Finset.sum_sub_distrib]
    exact le_rfl
  · refine bipro.ext_in fun s => ?_
    rw [Mor.seq_assoc,bipro.map_proj, ← Mor.seq_assoc,grid_proj,
      Mor.seq_assoc,grid_proj]
    simp [bipro.map_seq_map]

end


end Twin
end OAI.NumberTheory.Langlands.Law.Swap

namespace OAI.NumberTheory.Langlands.Port

open CategoryTheory.Langlands

open scoped Ac

variable {A : Ac} [Tensor A] [Abel A] [TensorExact A]
  {X Y : A} (p : Port X Y) {I : Type*} [Finite I]
  (U : Sb (copies I X)) (V : Sb X)

theorem push_proj_array (i : I) :
    (bipro.proj _ i).push ((p.array I).sub U) =
    p.sub ((bipro.proj _ i).push U) := by
  cases p
  rw [array_mk, sub_mk, sub_mk, (tRight_exact _).sub_push, ← Mor.seq_push, ← Mor.seq_push]
  simp

theorem pull_incl_array (i : I) :
    (bipro.incl (fun _ => Y) i).pull ((p.array I).sub U) =
    p.sub ((bipro.incl (fun _ => X) i).pull U) := by
  cases p
  rw [array_mk, sub_mk, sub_mk, (tRight_exact _).sub_pull]
  rw [IsoA.push_eq_pull, IsoA.push_eq_pull, ← Mor.seq_pull, ← Mor.seq_pull]
  simp [← Mor.seq_assoc]
  simp

theorem pull_proj_array (i : I) :
    (bipro.proj _ i).pull (p.sub V) =
    (p.array I).sub ((bipro.proj _ i).pull V) := by
  cases p with |mk P e =>
  let d := ((tRight P).biproIso (fun _ : I => X)).trans (bipro.iso (fun _ => e))
  rw [array_mk, sub_mk, sub_mk, (tRight_exact _).sub_pull, IsoA.push_eq_pull, d.push_eq_pull,
    ← Mor.seq_pull, ← Mor.seq_pull]
  suffices bipro.proj _ i ≫ₐ e.inv = d.inv ≫ₐ (tRight P).map (bipro.proj _ i) by rw [this]
  rw [← d.hom_isIso.cancel_left, IsoA.hom_inv_seq]
  simp [d]

end OAI.NumberTheory.Langlands.Port
