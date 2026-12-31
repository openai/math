module

public import OAI.NumberTheory.Langlands.WireSys.GenerateAttain
public import OAI.NumberTheory.Langlands.WireSys.Spec.SpecIso
public import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus
import Mathlib.Topology.Instances.Real.Lemmas

/-!
If a specialization carries generators by jointly compatible embeddings,
it is itself an embedding. Doesn't require attainment in the target.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.Spec

open scoped Ac
open Filter Sample

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C} (f : S.Spec T)

theorem attains {P : WireSys C} (e : P.Emb S) (g : P.Emb T)
    (he : ∀ {X} (p : P.pred X), f.sp (e p) = g p)
    (x : S.pred X) (hx : e.range.attain.mem x) :
    Emb.AttainRel e g x (f.sp x) := by
  obtain ⟨a, ha⟩ := (e.approx_range_iff x).mp (Sub.mem_attain_iff.mp hx)
  refine ⟨a, ha, ⟨squeeze_zero (fun n => err_nonneg _ _) (fun n => ?_) ha.tendsto⟩⟩
  change dist (T.ten.cyl _ _) (g (a n).p) / T.mass (a n).Y ≤
    dist (S.ten.cyl _ _) (e (a n).p) / S.mass (a n).Y
  rw [← g.mass_eq, ← e.mass_eq, ← f.sp_cyl, ← he]
  exact div_le_div_of_nonneg_right (f.dist_sp_le ..) (a n).pos.le

variable {ι : Type*} {R : ι → WireSys C}

theorem embedding_of_joint [Nonempty ι] (a : ∀ i, (R i).Emb S) (b : ∀ i, (R i).Emb T)
    (ha : (⨆ i, (a i).range).attain = ⊤)
    (hj : Emb.Joint a b)
    (he : ∀ i {X} (p : (R i).pred X), f.sp (a i p) = b i p) :
    ∃ e : S.Emb T, f = e.spec := by
  obtain ⟨g, hg⟩ := hj.exists_extension_iSup
  let U := ⨆ i, (a i).range
  have incl i : (a i).range ≤ U := le_iSup (fun i => (a i).range) i
  have hd := Emb.into_generated U incl (by rw [ha]; exact le_top)
  have heq : f.comp U.incl.spec = g.spec := by
    have : (⨆ i, ((a i).into U (incl i)).range) ≤ (f.comp U.incl.spec).eqLocus g := by
      refine iSup_le fun i => Emb.range_le_iff.mpr fun p => ?_
      rw [mem_eqLocus, comp_sp, Emb.spec_sp, Emb.incl_into, he, ← hg, Emb.comp_app]
    exact ext_of_attain_top _ _ hd (fun _ _ h => this h)
  have hr {X} (x : S.pred X) : Emb.AttainRel U.incl g x (f.sp x) := by
    refine f.attains _ _ ?_ _ ?_
    · intro _ p
      rw [← Emb.spec_sp, ← comp_sp, heq]; rfl
    · rw [Emb.range_incl, ha]; trivial
  exact ⟨f.isoEmb fun p q => ((hr p).dist_eq (hr q)).symm, rfl⟩

private theorem aux (x y : S.pred X) (h : dist x y ≤ dist (f.sp x) (f.sp y)) :
    rk (x ⊓ y) = rk (f.sp x ⊓ f.sp y) := by
  have e := le_antisymm h (f.dist_sp_le ..)
  simp only [dist_eq_rdist, rdist, gap, f.rk_sp] at e
  rw [inf_comm y, inf_comm (f.sp y)] at e
  linarith

/-- Isometry on pairs of cuts from either generating axis suffices. -/
theorem embedding_of_duo {P : WireSys C} (a : Bool → P.Emb S)
    (ha : (⨆ i, (a i).range).attain = ⊤)
    (h : ∀ i j {X} (x y : P.pred X),
      dist (a i x) (a j y) ≤ dist (f.sp (a i x)) (f.sp (a j y))) :
    ∃ e : S.Emb T, f = e.spec := by
  have hi i {X} (x y : P.pred X) : dist (f.sp (a i x)) (f.sp (a i y)) = dist x y :=
    (le_antisymm (f.dist_sp_le ..) (h ..)).trans ((a i).dist_app ..)
  apply f.embedding_of_joint a (fun i => (f.comp (a i).spec).isoEmb (hi i)) ha _ (fun _ _ _ => rfl)
  refine Emb.joint_of_all fun p => ?_
  rw [show (Finset.univ : Finset Bool) = {true,false} by decide]
  simp only [Finset.inf_insert, Finset.inf_singleton]
  exact aux _ _ _ (h ..)

end OAI.NumberTheory.Langlands.WireSys.Spec
