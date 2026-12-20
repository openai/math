module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Has
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Pi

import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Relink
import OAI.NumberTheory.ShaFiniteness.Bundle.WC.PiAux -- for the finite sum lemmas

/-! Finite product of tower links. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {κ : Type}

namespace Tower

variable {H : Stage} {N : H.Motion} [Finite κ]
variable {x : κ → Tower N}

private theorem eval_sends (L : ∀ j, (x j).Lat) (j) :
    (eval x j).Sends (Lat.pi L) (L j) :=
  fun _ h => (Lat.mem_pi.mp h) j

private theorem single_sends [DecidableEq κ] (L : ∀ j, (x j).Lat) (j) :
    (single x j).Sends (L j) (Lat.pi L) := by
  intro a ha
  rw [Lat.mem_pi]
  intro k
  by_cases e : k = j
  · subst k
    simpa using ha
  · simp [e]

private theorem eval_carries (U : ∀ j, (x j).Sub) (j) :
    (eval x j).Carries (Sub.pi U) (U j) :=
  fun _ h => (Sub.mem_pi.mp h) j

private theorem single_carries [DecidableEq κ] (U : ∀ j, (x j).Sub) (j) :
    (single x j).Carries (U j) (Sub.pi U) := by
  intro a ha
  rw [Sub.mem_pi]
  intro k
  by_cases e : k = j
  · subst k
    simpa using ha
  · simp [e]

private theorem down_pi (L : ∀ j, (x j).Lat) (t : ℝ) :
    (Lat.pi L).down t = Lat.pi (fun j => (L j).down t) := by
  ext z
  obtain ⟨u, rfl⟩ := ((pi x).roll t).surjective z
  rw [Lat.roll_mem_down, Lat.mem_pi, Lat.mem_pi]
  exact forall_congr' fun _ => Lat.roll_mem_down.symm

end Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable [D.Strict] [Finite κ]
variable {X : κ → TowerFam M} {x : κ → Tower N} (l : ∀ j, S.TLink (X j) (x j))

include l in
omit [D.Strict] in
private theorem pi_fits :
    s.FitsTower (fun i => Tower.pi fun j => X j i) := by
  let := Fintype.ofFinite κ
  refine (ScoreScale.Bound.sum (t := Finset.univ) (fun j _ => (l j).fits)).congr fun i => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold Tower.rank
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← vol_pi]
  rfl

theorem exists_pi :
    ∃ k : S.TLink (fun i => Tower.pi fun j => X j i) (Tower.pi x),
      k.root = (fun i => Lat.pi fun j => (l j).root i) ∧
      (∀ j, k.Maps (l j) (fun i => Tower.eval (fun c => X c i) j) (Tower.eval x j)) ∧
      (∀ [DecidableEq κ] j,
        (l j).Maps k (fun i => Tower.single (fun c => X c i) j) (Tower.single x j)) := by
  let := Fintype.ofFinite κ
  let d : DecidableEq κ := Classical.typeDecidableEq κ
  obtain ⟨z, n, r⟩ := S.hasTowerRoot (pi_fits l) (fun i => Lat.pi fun j => (l j).root i)
  have b : n.Bound (fun i => Lat.pi fun j => (l j).root i) := r ▸ n.bound_root
  let f j := n.map (l j) (fun i => Tower.eval (fun c => X c i) j)
  let p j := (l j).map n (fun i => Tower.single (fun c => X c i) j)
  have F (j) : n.Maps (l j) (fun i => Tower.eval (fun c => X c i) j) (f j) :=
    (bounded_of_sends b (l j).bound_root (.of_forall fun _ => eval_sends ..)).maps
  have P (j) : (l j).Maps n (fun i => Tower.single (fun c => X c i) j) (p j) :=
    (bounded_of_sends (l j).bound_root b (.of_forall fun i =>
      single_sends (x := fun c => X c i) (fun c => (l c).root i) j)).maps

  have iden := (Maps.sum fun j (_ : j ∈ Finset.univ) => (P j).comp (F j)).eq n.maps_id
    (.of_forall fun i => Tower.Hom.ext fun a => by
      simp only [Tower.Hom.sum_apply, Tower.Hom.comp_apply]
      exact Tower.sum_single a)
  have fp (j a) : f j (p j a) = a :=
    DFunLike.congr_fun (((F j).comp (P j)).eq (l j).maps_id (.of_forall fun _ =>
      Tower.Hom.ext fun _ => by simp)) a
  have off {j k} (h : j ≠ k) (a) : f j (p k a) = 0 :=
    DFunLike.congr_fun (((F j).comp (P k)).eq ((l k).maps_zero (l j)) (.of_forall fun _ =>
      Tower.Hom.ext fun _ => by simp [h])) a
  let e : z ≅ₜ Tower.pi x := {
    hom := Tower.Hom.pi f
    inv := ∑ j, (p j).comp (Tower.eval x j)
    left a := by
      have h := DFunLike.congr_fun iden a
      rw [Tower.Hom.sum_apply] at h ⊢
      exact h
    right a := by
      funext j
      simp only [Tower.Hom.pi_apply, Tower.Hom.sum_apply, _root_.map_sum, Tower.Hom.comp_apply]
      rw [Finset.sum_eq_single j]
      · exact fp _ _
      · exact fun _ _ h => off (Ne.symm h) _
      · simp
  }

  obtain ⟨k, w, j, j'⟩ := n.exists_relink e
  refine ⟨k, w.trans r, ?_, ?_⟩
  · intro c
    have fe : (f c).comp e.inv = Tower.eval x c :=
      Tower.Hom.ext fun a => congrArg (Tower.eval x c) (e.right a)
    rw [← fe]
    exact (F c).comp j'
  · intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    intro c
    have ep : e.hom.comp (p c) = Tower.single x c := by
      apply Tower.Hom.ext; intro z
      funext i
      change f i (p c z) = _
      by_cases h : i = c
      · subst i; rw [fp, Tower.single_apply_same]
      · rw [off h, Tower.single_apply_of_ne h]
    rw [← ep]
    exact j.comp (P c)

/-- Product of finitely many tower links. -/
def pi : S.TLink (fun i => Tower.pi fun j => X j i) (Tower.pi x) := (exists_pi l).choose

@[simp] theorem pi_root : (pi l).root = (fun i => Lat.pi fun j => (l j).root i) :=
  (exists_pi l).choose_spec.1

theorem maps_eval (j) :
    (pi l).Maps (l j) (fun i => Tower.eval (fun c => X c i) j) (Tower.eval x j) :=
  (exists_pi l).choose_spec.2.1 j

theorem maps_single [DecidableEq κ] (j) :
    (l j).Maps (pi l) (fun i => Tower.single (fun c => X c i) j) (Tower.single x j) :=
  (exists_pi l).choose_spec.2.2 j

theorem sub_pi (U : ∀ j, (X j).Subs) :
    (pi l).sub (fun i => Tower.Sub.pi fun j => U j i) =
      Tower.Sub.pi (fun j => (l j).sub (U j)) := by
  let := Fintype.ofFinite κ
  classical
  let R := (pi l).sub (fun i => Tower.Sub.pi fun j => U j i)
  apply le_antisymm
  · intro z hz
    apply Tower.Sub.mem_pi.mpr
    intro j
    have h : (Tower.eval x j).Carries R ((l j).sub (U j)) :=
      (maps_eval l j).carries (.of_forall fun i =>
        Tower.eval_carries (x := fun c => X c i) (fun c => U c i) j)
    exact h hz

  · intro z hz
    rw [← Tower.sum_single z]
    apply R.sg.sum_mem
    intro j _
    have h : (Tower.single x j).Carries ((l j).sub (U j)) R :=
      (maps_single l j).carries (.of_forall fun i =>
        Tower.single_carries (x := fun c => X c i) (fun c => U c i) j)
    exact h (Tower.Sub.mem_pi.mp hz j)

variable {l} {L : ∀ j, (X j).Lats} {L' : ∀ j, (x j).Lat}

theorem bound_pi (h : ∀ j, (l j).Bound (L j)) :
    (pi l).Bound (fun i => Lat.pi fun j => L j i) := by
  rw [Bound, pi_root]
  constructor
  · obtain ⟨t, ht⟩ := (eventually_all.mpr fun j => (h j).root_near.upper).exists
    use t
    filter_upwards [eventually_all.mpr ht] with i hi
    rw [Tower.down_pi]
    exact fun _ z => Lat.mem_pi.mpr fun j => hi j (Lat.mem_pi.mp z j)
  · obtain ⟨t, ht⟩ := (eventually_all.mpr fun j => (h j).root_near.lower).exists
    use t
    filter_upwards [eventually_all.mpr ht] with i hi
    rw [Tower.down_pi]
    exact fun _ z => Lat.mem_pi.mpr fun j => hi j (Lat.mem_pi.mp z j)

theorem join_pi (h : ∀ j, (l j).Join (L j) (L' j)) :
    (pi l).Join (fun i => Lat.pi fun j => L j i) (Lat.pi L') := by
  let := Fintype.ofFinite κ
  classical
  let R := (pi l).lat (fun i => Lat.pi fun j => L j i)
  have k := (bound_pi fun j => (h j).bound).join
  suffices R = Lat.pi L' from this ▸ k

  apply le_antisymm
  · intro z hz
    exact Lat.mem_pi.mpr fun j => (maps_eval l j).sends k (h j)
      (.of_forall fun i => Tower.eval_sends (x := fun c => X c i) (fun c => L c i) j) hz
  · intro z hz
    rw [← Tower.sum_single z]
    apply R.sg.sum_mem
    intro j _
    exact (maps_single l j).sends (h j) k
      (.of_forall fun i => Tower.single_sends (x := fun c => X c i) (fun c => L c i) j)
      (Lat.mem_pi.mp hz j)

theorem maps_pi {Z : TowerFam M} {z : Tower N} {n : S.TLink Z z}
    {f : ∀ j, Z.Arrow (X j)} {f' : ∀ j, z ⟶ₜ x j}
    (p : ∀ j, n.Maps (l j) (f j) (f' j)) :
    n.Maps (pi l) (fun i => Tower.Hom.pi fun j => f j i) (Tower.Hom.pi f') := by
  let := Fintype.ofFinite κ
  classical
  rw [Tower.Hom.pi_eq_sum]
  exact (Maps.sum fun j (_ : j ∈ Finset.univ) => (maps_single l j).comp (p j)).congr
    (.of_forall fun i => (Tower.Hom.pi_eq_sum _).symm)

theorem maps_piMap {Z : κ → TowerFam M} {z : κ → Tower N}
    {n : ∀ j, S.TLink (Z j) (z j)}
    {f : ∀ j, (Z j).Arrow (X j)} {f' : ∀ j, z j ⟶ₜ x j}
    (p : ∀ j, (n j).Maps (l j) (f j) (f' j)) :
    (pi n).Maps (pi l) (fun i => Tower.Hom.piMap fun j => f j i) (Tower.Hom.piMap f') :=
  maps_pi fun j => (p j).comp (maps_eval n j)

end StagePortal.Swing.TLink
end OAI.NumberTheory.ShaFiniteness
