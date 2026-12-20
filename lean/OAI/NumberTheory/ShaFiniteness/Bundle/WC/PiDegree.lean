module
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Grade
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.PiOps

/-!
# Degree and semistability of finite products
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

namespace WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A B : W.Bundle}

theorem deg_map_split {p j} (hp : A.Integral B p) (hj : B.Integral A j)
    (h : Function.RightInverse j p) (X) (hX : j.map (p.map X) ≤ X) :
    A.deg X = A.deg (X ⊓ p.ker) + B.deg (p.map X) := by
  refine (Integral.map hp X).antisymm ?_
  have hh : p.map X ⊓ j.comap (X ⊓ p.ker) = ⊥ := by
    apply bot_unique
    intro y hy
    have : p (j y) = 0 := hy.2.2
    exact (h y).symm.trans this
  have he : j.map (p.map X) ⊔ X ⊓ p.ker = X := by
    refine (sup_le hX inf_le_left).antisymm ?_
    intro x hx
    have ht : j (p x) ∈ j.map (p.map X) :=
      Obj.Hom.mem_map.mpr ⟨_,Obj.Hom.mem_map.mpr ⟨_,hx,rfl⟩,rfl⟩
    refine Cut.mem_sup.mpr ⟨_,ht, x - j (p x),
      ⟨X.sub_mem hx (hX ht), ?_⟩, add_sub_cancel ..⟩
    change p _ = 0
    rw [map_sub, h (p x), sub_self]
  rw [add_comm]
  exact (Integral.grade hj (p.map X) (X ⊓ p.ker)).trans_eq (by rw [hh,he,B.deg_bot,zero_add])

section
variable {ι : Type} [Fintype ι] (D : ι → W.Bundle)

private def On (s : Finset ι) (X : (pi D).obj.Cut) : Prop :=
  ∀ x ∈ X, ∀ i ∉ s, x i = 0

variable {D}
private theorem On.empty {X} (h : On D ∅ X) : (pi D).deg X = 0 := by
  have : X = ⊥ := bot_unique (fun x hx => funext fun i => h x hx i (by simp))
  rw [this,(pi D).deg_bot]

local notation "P[" D "," i "]" => Obj.eval (fun i => (D i).obj) i
local notation "J[" D "," i "]" => Obj.single (fun i => (D i).obj) i

omit [W.Sound] in
private theorem On.erase [DecidableEq ι] {i s X} (h : On D (insert i s) X) :
    On D s (X ⊓ P[D,i].ker) := by
  intro x hx j hj
  rcases eq_or_ne j i with rfl | ne
  · exact hx.2
  exact h x hx.1 j (by simp [ne,hj])

variable (D)

theorem deg_pi (Y : ∀ i, (D i).obj.Cut) :
    (pi D).deg (Cut.pi Y) = ∑ i, (D i).deg (Y i) := by
  classical
  suffices ∀ s X, On D s X → X ≤ Cut.pi Y → (∀ i ∈ s, J[D,i].map (Y i) ≤ X) →
      (pi D).deg X = ∑ i ∈ s, (D i).deg (Y i) by
    refine this _ _ (by simp [On]) le_rfl (fun i _ =>
      Obj.Hom.map_le.mpr fun x hx => Cut.mem_pi.mpr fun j => ?_)
    rcases eq_or_ne j i with rfl | ne
    · rwa [Obj.single_apply_same]
    · rw [Obj.single_apply_of_ne ne]
      exact (Y j).sg.zero_mem
  intro s
  induction s using Finset.induction_on with
  | empty => intro X h _ _; rw [h.empty,Finset.sum_empty]
  | insert i s hi ih =>
    intro X h hle hge
    rw [Finset.forall_mem_insert] at hge
    have he : P[D,i].map X = Y i := by
      apply le_antisymm (Obj.Hom.map_le.mpr fun _ hx => Cut.mem_pi.mp (hle hx) i)
      intro x hx
      exact Obj.Hom.mem_map.mpr ⟨_,hge.1 (Obj.Hom.mem_map.mpr ⟨_,hx,rfl⟩),
        Obj.single_apply_same (A := fun i => (D i).obj) i x⟩
    rw [deg_map_split (integral_eval D i) (integral_single D i)
        (Obj.single_apply_same (A := fun i => (D i).obj) i) X (by rw [he]; exact hge.1),
      ih _ h.erase (inf_le_left.trans hle), he, Finset.sum_insert hi, add_comm]
    exact fun j hj => le_inf (hge.2 j hj) (Obj.Hom.map_le.mpr fun y _ =>
      Obj.single_apply_of_ne (A := fun i => (D i).obj) (show i ≠ j by rintro rfl; contradiction) y)

@[simp] theorem mass_pi : (pi D).mass = ∑ i, (D i).mass := by
  have h := deg_pi D (fun _ => ⊤)
  rw [Cut.pi_top,deg_top] at h
  apply WithBot.coe_injective
  rw [h]
  simp only [deg_top]
  exact (map_sum WithBot.addHom (fun i => (D i).mass) _).symm

end

variable {ι : Type} [Finite ι] {D : ι → W.Bundle}

theorem Neutral.pi {Y : ∀ i, (D i).obj.Cut} (h : ∀ i, (D i).Neutral (Y i)) :
    (pi D).Neutral (Cut.pi Y) := by
  let := Fintype.ofFinite ι
  rw [Neutral,deg_pi]
  exact Finset.sum_eq_zero (fun i _ => h i)

theorem Semistable.pi (h : ∀ i, (D i).Semistable) : (pi D).Semistable := by
  classical
  let := Fintype.ofFinite ι
  constructor
  · have h0 := Neutral.pi (fun i => (h i).top)
    rwa [Cut.pi_top] at h0
  · suffices ∀ s X, On D s X → (Bundle.pi D).deg X ≤ 0 from
      fun X => this Finset.univ X (by simp [On])
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun X hX => hX.empty.le
    | insert i s hi ih =>
      intro X hX
      exact (Integral.map (integral_eval D i) X).trans (add_nonpos (ih _ hX.erase) ((h i).le _))

end WC.Bundle

end OAI.NumberTheory.ShaFiniteness
