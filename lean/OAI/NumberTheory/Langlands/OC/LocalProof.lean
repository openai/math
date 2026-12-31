module

public import OAI.NumberTheory.Langlands.OC.Local
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.OC.Realization.Rendered
import OAI.NumberTheory.Langlands.OC.BudgetApprox
import OAI.NumberTheory.Langlands.OC.Gauge
import OAI.NumberTheory.Langlands.OC.TameBasic
import OAI.NumberTheory.Langlands.OC.MatBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LComplete
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShowStructural

/-!
Pass to local matrices by approximation and completeness.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

private abbrev entry {s : Scale} {X Y : Space s} {R : Type} [SeminormedRing R] :
    Gauge (Mat X Y R) where
  ball := Mat.AtMost
  mono := Mat.AtMost.mono
  add := Mat.AtMost.add
  neg := Mat.AtMost.neg
  zero := Mat.atMost_zero

private abbrev cost {R : Arith} {v : R.Place} [v.Central] {X Y : v.L} :
    Gauge (Mor X Y) where
  ball := v.HasBound
  mono := Arith.Place.HasBound.mono
  add := Arith.Place.HasBound.add
  neg := Arith.Place.HasBound.neg
  zero := v.hasBound_zero X Y

variable [PathAPI] [AdeleBoxBound]

namespace Realization

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} (v : Place F) [(B.place F v).Central]

variable (A C : Wire s)
variable {M N : Mat A.space C.space v.Comp}

theorem loc_spec (h : M.Tame) : r.LocSpec v A C M (r.loc v A C M) := by
  apply r.locSpec_of_exists
  let D := {x : Mat A.space C.space F // x.Admissible}
  let f := fun i : D => i.1.atPlace v
  let z := fun i : D => r.rendered v A C i.1
  have lip : ∀ i j t, entry.ball (f i - f j) t → cost.ball (z i - z j) t := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ t e
    dsimp only [z]
    rw [← r.rendered_sub v hx hy]
    apply r.rendered_bound v (hx.sub hy)
    rwa [show (x-y).atPlace v = x.atPlace v - y.atPlace v from Mat.ext (fun i a b => map_sub (algebraMap F v.Comp) _ _)]
  have approx (t) : ∃ i, entry.ball (f i - M) t := by
    obtain ⟨_,e⟩ := h.bound
    obtain ⟨x,_,hx,_,q⟩ := Mat.approx_one h.grade v e t
    exact ⟨⟨x,hx.admissible⟩,q⟩
  obtain ⟨y,k⟩ := Gauge.extension f z lip approx (Arith.Place.hasBound_complete atBot)
  exact ⟨y, fun x p => k ⟨x,p⟩⟩

private theorem bound_loc (h : M.Tame) {t} (e : M.AtMost t) :
    (B.place F v).HasBound (r.loc v A C M) t := by
  have k : cost.ball (r.loc v A C M - r.rendered v A C 0) t :=
    r.loc_spec v A C h 0 (Mat.budget_zero h.grade 0).admissible t (by
      rw [show (Mat.atPlace (0 : Mat A.space C.space F) v) = 0 from
        Mat.ext fun _ _ _ => map_zero (algebraMap F v.Comp), sub_zero]
      exact e)
  rwa [r.rendered_zero v h.grade, sub_zero] at k

private theorem loc_at {x : Mat A.space C.space F} (h : x.Admissible) :
    r.loc v A C (x.atPlace v) = r.rendered v A C x :=
  sub_eq_zero.mp <| Arith.Place.eq_zero_of_hasBound fun t =>
    r.loc_spec v A C (h.tame v) x h t (by rw [sub_self]; exact Mat.atMost_zero t)

private theorem loc_unique (h : M.Tame) {p}
    (u : ℝ → Mat A.space C.space F)
    (ok : ∀ i, (u i).Admissible)
    (left : entry.Lim (fun i => (u i).atPlace v) M)
    (right : cost.Lim (fun i => r.rendered v A C (u i)) p) :
    r.loc v A C M = p := by
  apply sub_eq_zero.mp
  apply Arith.Place.eq_zero_of_hasBound
  intro t
  obtain ⟨i,l,b⟩ := ((left.lim t).and (right.lim t)).exists
  exact cost.trans (r.loc_spec v A C h _ (ok i) _ (entry.symm l)) b

private theorem loc_approx (h : M.Tame) :
    ∃ u : ℝ → Mat A.space C.space F, (∀ i, (u i).Admissible) ∧
      entry.Lim (fun i => (u i).atPlace v) M ∧
      cost.Lim (fun i => r.rendered v A C (u i)) (r.loc v A C M) := by
  obtain ⟨_, hb⟩ := h.bound
  choose u _ ok _ hu using (Mat.approx_one h.grade v hb)
  have left : entry.Lim (fun i => (u i).atPlace v) M := ⟨h.bound,fun t =>
    (eventually_le_atBot t).mono fun i k => (hu i).mono k⟩
  refine ⟨u,fun i => (ok i).admissible,left,(B.place F v).exists_hasBound _,fun t =>
    (left.lim t).mono fun i e =>
      cost.symm (r.loc_spec v A C h _ (ok i).admissible _ (entry.symm e))⟩

private theorem loc_congr (h : M.Tame) (e : ∀ᶠ i in s.U, M i = N i) :
    r.loc v A C M = r.loc v A C N := by
  obtain ⟨u,o,l,k⟩ := r.loc_approx v A C h
  have n := Mat.tame_admission.congr h e
  refine (r.loc_unique v A C n u o ⟨n.bound,fun t => (l.lim t).mono fun i b => ?_⟩ k).symm
  exact Mat.AtMost.congr b (e.mono fun j a => congrArg (_ - ·) a)

private theorem loc_add (h : M.Tame) (k : N.Tame) :
    r.loc v A C (M + N) = r.loc v A C M + r.loc v A C N := by
  obtain ⟨u,a,l,p⟩ := r.loc_approx v A C h
  obtain ⟨z,b,j,q⟩ := r.loc_approx v A C k
  refine r.loc_unique v A C (Mat.tame_admission.add h k) (fun i => u i + z i)
    (fun i => (a i).add (b i)) ((l.add j).congr ?_) ((p.add q).congr ?_)
  · exact fun i => (Mat.map_add (algebraMap F v.Comp) ..).symm
  · exact fun i => (r.rendered_add v (a i) (b i)).symm

private theorem loc_seq (D : Wire s) {Z : Mat C.space D.space v.Comp}
    (h : M.Tame) (k : Z.Tame) :
    r.loc v A D (M.seq Z) = r.loc v A C M ≫ₐ r.loc v C D Z := by
  obtain ⟨u,a,l,p⟩ := r.loc_approx v A C h
  obtain ⟨z,b,j,q⟩ := r.loc_approx v C D k
  refine r.loc_unique v A D (Mat.tame_admission.seq h k) (fun i => (u i).seq (z i))
    (fun i => (a i).seq (b i)) ?_ ?_
  · exact (l.bilinear (k := entry) j Mat.seq Mat.add_seq Mat.seq_add Mat.AtMost.seq).congr
      fun i => (Mat.map_seq (algebraMap F v.Comp) ..).symm
  · exact (p.bilinear (k := cost) q Mor.seq Mor.add_seq Mor.seq_add Arith.Place.HasBound.seq).congr
      fun i => (r.rendered_seq v (a i) (b i)).symm

variable [B.R.SlopeTensor]

private theorem loc_tensor (D E : Wire s) {Z : Mat D.space E.space v.Comp}
    (h : M.Tame) (k : Z.Tame) :
    r.loc v (.pair A D) (.pair C E) (M.tensor Z) =
      r.loc v A C M ⊗ₐ r.loc v D E Z := by
  obtain ⟨u,a,l,p⟩ := r.loc_approx v A C h
  obtain ⟨z,b,j,q⟩ := r.loc_approx v D E k
  refine r.loc_unique v (.pair A D) (.pair C E) (Mat.tame_admission.tensor h k)
    (fun i => (u i).tensor (z i)) (fun i => (a i).tensor (b i)) ?_ ?_
  · exact (l.bilinear (k := entry) j Mat.tensor Mat.add_tensor Mat.tensor_add Mat.AtMost.tensor).congr
      fun i => (Mat.map_tensor (algebraMap F v.Comp) ..).symm
  · exact (p.bilinear (k := cost) q tMap add_tMap tMap_add Arith.Place.HasBound.tensor).congr
      fun i => (r.rendered_tensor v (a i) (b i)).symm

private theorem loc_struct {x : Mat A.space C.space F} (h : x.Budget 0)
    (e : x.atPlace v = M) {y} (g : r.map A C x = y) :
    (r.atPlace v).map A C M = (B.place F v).showing (r.obj A) (r.obj C) y := by
  subst M y
  exact r.loc_at v A C h.admissible

private theorem loc_law_proof : (r.atPlace v).Law Mat.Tame where
  congr := r.loc_congr v _ _
  id A := (r.loc_struct v A A (Mat.budget_id ..)
    (Mat.map_id (algebraMap F v.Comp) _) ((r.good F).id A)).trans ((B.place F v).showing_aid _)
  add := r.loc_add v _ _
  seq := r.loc_seq v _ _ _
  tensor := r.loc_tensor v _ _ _ _
  assoc X Y Z := (r.loc_struct v _ _ (Mat.budget_assoc ..)
    (Mat.map_ofFn (algebraMap F v.Comp) _) ((r.good F).assoc X Y Z)).trans
      ((B.place F v).showing_tAssoc ..)
  braid X Y := (r.loc_struct v _ _ (Mat.budget_braid ..)
    (Mat.map_ofFn (algebraMap F v.Comp) _) ((r.good F).braid X Y)).trans
      ((B.place F v).showing_tBraid ..)
  lUnit X := (r.loc_struct v _ _ (Mat.budget_lUnit ..)
    (Mat.map_ofFn (algebraMap F v.Comp) _) ((r.good F).lUnit X)).trans
      ((B.place F v).showing_tLUnit ..)
  rUnit X := (r.loc_struct v _ _ (Mat.budget_rUnit ..)
    (Mat.map_ofFn (algebraMap F v.Comp) _) ((r.good F).rUnit X)).trans
      ((B.place F v).showing_tRUnit ..)

end Realization

theorem localProof : LocalAPI where
  loc_law r _ v _ := Realization.loc_law_proof r v
  loc_bound := Realization.bound_loc
  loc_global := Realization.loc_at

end OAI.NumberTheory.Langlands.OC
