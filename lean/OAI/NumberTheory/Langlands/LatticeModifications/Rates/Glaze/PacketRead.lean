module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.FPi
public import OAI.NumberTheory.Langlands.EN.TensPi
import OAI.NumberTheory.Langlands.Digit.Direct

/-!
# Read packets by tensoring

The physical reading respects finite tensors, by binary assembly and label
covariance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze

open Digit EN Canvas ArithmeticIntersections.Meters
open AddMonoidHom (single)

private lemma project_comp {p : ℕ} [Fact p.Prime]
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) (f : A →+ B) (x : DShell p A) :
    project g (project f x) = project (g.comp f) x := by
  funext u
  simp only [project, Submodule.map_comp, DA.loc_comp]

private lemma project_coprod {p : ℕ} [Fact p.Prime]
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ C) (g : B →+ C) (x : DShell p A) (y : DShell p B) :
    project (f.coprod g) (direct x y) = project f x ⊔ project g y := by
  have sup (x y : DShell p (A × B)) : project (f.coprod g) (x ⊔ y) =
      project (f.coprod g) x ⊔ project (f.coprod g) y := by
    funext u
    exact Submodule.map_sup _ _ _
  rw [direct, sup, project_comp, project_comp]
  simp

variable [Digit.ShellAPI]
  {p : Nat.Primes} {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ}
  (ok : P.Valid w)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (D : ι → ALab finiteKit) [∀ i, PPower p (D i)]
  {x : ∀ i, DShell p (D i)}

local notation "sg" => single (fun i => (D i : Type))

include ok

omit [Fintype ι] in
private lemma read_build (hx : ∀ i, (physical p _).valid (x i)) (s : Finset ι) :
    ∃ (L : ALab finiteKit) (j : L →+ (∀ i, D i)) (k : (∀ i, D i) → L) (y : DShell p L),
      PPower p L ∧ Function.Injective j ∧
      (∀ a i, i ∉ s → j a i = 0) ∧
      (∀ b i, i ∈ s → j (k b) i = b i) ∧
      (physical p L).valid y ∧
      project j y = s.sup (fun i => project (sg i) (x i)) ∧
      tile k (P.read L y) = ∏ i ∈ s, tile (fun b : (∀ i, D i) => b i) (P.read (D i) (x i)) := by
  induction s using Finset.induction with
  | empty =>
      let L := finiteKit.aunit
      let : PPower p L := inferInstanceAs (PPower p Unit)
      refine ⟨L, 0, (fun _ => ()), (physical p L).std, inferInstance, ?_,
        fun _ _ _ => rfl, by simp, (physical p L).valid_std, ?_, ?_⟩
      · rintro ⟨⟩ ⟨⟩ -
        rfl
      · rw [Finset.sup_empty]
        funext u
        rw [project, DA.loc_zero, Submodule.map_zero]
        rfl
      · rw [(ok.laws L).std, Finset.prod_empty]
        exact tile_unit_zero
  | @insert i s hi ih =>
      obtain ⟨L,j,k,y,hp,hj,out,inside,hy,hproj,htile⟩ := ih
      refine ⟨(D i).prod L, (sg i).coprod j, (fun b => (b i, k b)), direct (x i) y,
        inferInstanceAs (PPower p (D i × L)), ?_, ?_, ?_,
        IsShellOn.direct (hx i) hy, ?_, ?_⟩
      · rintro ⟨a,b⟩ ⟨c,d⟩ h
        change (Pi.single i a : (∀ i, D i)) + j b = Pi.single i c + j d at h
        have e : a = c := by simpa [out _ i hi] using congrFun h i
        subst c
        exact Prod.ext rfl (hj (add_left_cancel h))
      · rintro ⟨a,b⟩ r hr
        change (Pi.single i a : (∀ i, D i)) r + j b r = _
        rw [Finset.mem_insert, not_or] at hr
        rw [Pi.single_eq_of_ne hr.1, out _ _ hr.2, add_zero]
      · intro b r hr
        change (Pi.single i (b i) : (∀ i, D i)) r + j (k b) r = _
        rcases Finset.mem_insert.mp hr with rfl|hr
        · rw [Pi.single_eq_same, out _ _ hi, add_zero]
        · rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hr hi), inside b r hr, zero_add]
      · exact (project_coprod (sg i) j (x i) y).trans (by rw [hproj, Finset.sup_insert])
      · rw [ok.direct (D i) L (hx i) hy, Finset.prod_insert hi, ← htile]
        rfl

lemma read_packet (hx : ∀ i, (physical p _).valid (x i)) :
    P.read (.fpi D) (directPi x) =
      tensPi (.fpi _) (fun i => P.read (D i) (x i)) := by
  obtain ⟨L,j,k,y,hp,hj,_,inside,hy,hproj,htile⟩ := read_build ok D hx Finset.univ
  have jk b : j (k b) = b := funext fun i => inside b i (Finset.mem_univ i)
  let f : L ≃+ ALab.fpi D :=
    { j with invFun := k, left_inv := fun _ => hj (jk _), right_inv := jk }
  have h : project f.toAddMonoidHom y = directPi x := by
    exact hproj.trans (by simp [Finset.sup_eq_iSup, directPi])
  rw [← h]
  refine (ok.project L (.fpi D) f hy).trans ?_
  apply tile_id_eq.mp
  rw [tile_push, tile_id_tensPi]
  exact htile

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze
