module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Assembling a finite sum in a step
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac

namespace BiproData

variable {C : Ac} {J : Type*} [Finite J] {X Y : J → C}
variable (P : BiproData X) (Q : BiproData Y) (e : ∀ j, IsoA (X j) (Y j))

/-- Changing presentations and terms of a biproduct simultaneously. -/
def viaIso : IsoA P.obj Q.obj :=
  P.iso.trans ((bipro.iso e).trans Q.iso.symm)

theorem viaIso_incl (j) :
    P.incl j ≫ₐ (P.viaIso Q e).hom = (e j).hom ≫ₐ Q.incl j := by
  rw [viaIso]
  change P.incl j ≫ₐ P.iso.hom ≫ₐ bipro.map _ ≫ₐ Q.iso.inv = _
  rw [raₐ% incl_iso_hom, bipro.incl_map_seq, incl_iso_inv]

theorem viaIso_proj (j) :
    (P.viaIso Q e).hom ≫ₐ Q.proj j = P.proj j ≫ₐ (e j).hom := by
  rw [viaIso]
  change (P.iso.hom ≫ₐ bipro.map _ ≫ₐ Q.iso.inv) ≫ₐ _ = _
  rw [Mor.seq_assoc, Mor.seq_assoc, iso_inv_proj, bipro.map_proj, raₐ% iso_hom_proj]

end BiproData

namespace LatticeModifications.Heart.Clasp

variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {H : I → Heart}
variable {G : Ac.{0}} {E : AF G (step U H).C}
variable {J : Type*} [Finite J]
variable {X : J → G} {X' : ∀ i, J → (H i).C}
variable (P : BiproData X) (P' : ∀ i, BiproData (X' i))
variable (x : ∀ j, Clasp E (X j) (fun i => X' i j))

include x in
theorem sum_ok : (plan U H).ok (fun i => (P' i).obj) := by
  have h (j : J) : ∃ b, ∀ᶠ i in U.f, len _ (X' i j) ≤ b := (x j).ok
  choose b hb using h
  let := Fintype.ofFinite J
  refine ⟨∑ j, b j, ?_⟩
  filter_upwards [eventually_all.mpr hb] with i hi
  rw [(len _).iso (P' i).iso, Length.apply_bipro]
  exact Finset.sum_le_sum fun j _ => hi j

omit [Finite J] in
theorem sum_map [Fintype J] (A B : (plan U H).cat)
    (f : J → ∀ i, Mor (A.rep i) (B.rep i)) :
    ∑ j, (plan U H).map A B (f j) =
      (plan U H).map A B (fun i => ∑ j, f j i) := by
  generalize (Finset.univ : Finset J) = s
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s h ih => simp only [Finset.sum_insert h, ih, ULPlan.map_add]

@[instance_reducible]
def sumObj : (plan U H).cat :=
  (plan U H).obj _ (sum_ok P' x)

def sumData : BiproData (fun j => (x j).obj) := by
  let A := sumObj P' x
  let l (j) := (plan U H).map (x j).obj A fun i => (P' i).incl j
  let r (j) := (plan U H).map A (x j).obj fun i => (P' i).proj j
  refine ⟨A,l,r,fun j => ?_,fun {j k} h => ?_, ?_⟩
  · dsimp only [l,r]
    rw [← ULPlan.map_seq]; simp only [BiproData.diag]; rfl
  · dsimp only [l,r]
    rw [← ULPlan.map_seq]
    simp only [BiproData.off _ h]
    exact ULPlan.map_zero ..
  · let := Fintype.ofFinite J
    have h : ∑ j, r j ≫ₐ l j = aid A := by
      simp only [l, r, ← ULPlan.map_seq, sum_map]
      rw [← ULPlan.map_aid]
      exact ULPlan.map_congr _ _ _ fun i => (P' i).total
    intro Y f g e
    rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← h]
    simp only [Mor.sum_seq, Mor.seq_assoc, e]

/-- Clasp of a finite sum, using specified presentations on both sides. -/
def sum : Clasp E P.obj (fun i => (P' i).obj) where
  ok := sum_ok P' x
  iso := (E.mapBipro P).viaIso (sumData P' x) (fun j => (x j).iso)

theorem rel_incl (j) :
    (x j).Rel (sum P P' x) (P.incl j) (fun i => (P' i).incl j) := by
  rw [rel_iff]
  exact (E.mapBipro P).viaIso_incl (sumData P' x) (fun j => (x j).iso) j

theorem rel_proj (j) :
    (sum P P' x).Rel (x j) (P.proj j) (fun i => (P' i).proj j) := by
  rw [rel_iff]
  exact ((E.mapBipro P).viaIso_proj (sumData P' x) (fun j => (x j).iso) j).symm

theorem sum_map_isIso (d : ∀ j i, Mor (X' i j) (X' i j))
    (p : ∀ i, Mor (P' i).obj (P' i).obj)
    (hd : ∀ j, ((x j).map (x j) (d j)).IsIso)
    (hp : ∀ i j, (P' i).incl j ≫ₐ p i = d j i ≫ₐ (P' i).incl j) :
    ((sum P P' x).map (sum P P' x) p).IsIso := by
  let a := sum P P' x
  let D := sumData P' x
  have h : (D.viaIso D (fun j => (hd j).iso)).hom = a.map a p := by
    apply D.ext_out
    intro j
    rw [BiproData.viaIso_incl, Mor.IsIso.iso_hom]
    change
      _ ≫ₐ (x j).map a _ = (x j).map a _ ≫ₐ _
    rw [← map_seq, ← map_seq]
    exact ULPlan.map_congr _ _ _ fun i => (hp i j).symm
  change (a.map a p).IsIso
  rw [← h]
  exact IsoA.hom_isIso _

variable {K : Type*} [Finite K] {Y : K → G} {Y' : ∀ i, K → (H i).C}
variable (Q : BiproData Y) (Q' : ∀ i, BiproData (Y' i))
variable (y : ∀ k, Clasp E (Y k) (fun i => Y' i k))

theorem sum_sail {f : Mor P.obj Q.obj} {g : ∀ i, Mor (P' i).obj (Q' i).obj}
    (d : ∀ j i, Mor (X' i j) (X' i j)) {p : ∀ i, Mor (P' i).obj (P' i).obj}
    (hd : ∀ j, ((x j).map (x j) (d j)).IsIso)
    (hp : ∀ i j, (P' i).incl j ≫ₐ p i = d j i ≫ₐ (P' i).incl j)
    (h : ∀ j k, (x j).Sail (y k) (P.incl j ≫ₐ f ≫ₐ Q.proj k) (d j)
      (fun i => (P' i).incl j ≫ₐ g i ≫ₐ (Q' i).proj k)) :
    (sum P P' x).Sail (sum Q Q' y) f p g := by
  refine ⟨sum_map_isIso P P' x d p hd hp, ?_⟩
  let a := sum P P' x
  let b := sum Q Q' y
  apply (sumData P' x).ext_out
  intro j
  apply (sumData Q' y).ext_in
  intro k
  let l : ∀ i, Mor _ _ := fun i => (P' i).incl j
  let r : ∀ i, Mor _ _ := fun i => (Q' i).proj k
  change ((x j).map a l ≫ₐ a.map a p ≫ₐ a.lift b f) ≫ₐ b.map (y k) r =
    ((x j).map a l ≫ₐ a.map b g) ≫ₐ b.map (y k) r
  have hl : (x j).map a l = (x j).lift a (P.incl j) := rel_incl P P' x j
  have hr : b.map (y k) r = b.lift (y k) (Q.proj k) := rel_proj Q Q' y k
  have e : (x j).map a l ≫ₐ a.map a p = (x j).map (x j) (d j) ≫ₐ (x j).map a l := by
    rw [← map_seq, ← map_seq]
    exact ULPlan.map_congr _ _ _ fun i => hp i j
  conv_rhs => rw [Mor.seq_assoc, ← map_seq, ← map_seq]
  rw [← Mor.seq_assoc _ (a.map a p), e, hl, hr, Mor.seq_assoc, Mor.seq_assoc,
    ← lift_seq, ← lift_seq]
  exact (h j k).eq

theorem sum_rel {f : Mor P.obj Q.obj} {g : ∀ i, Mor (P' i).obj (Q' i).obj}
    (h : ∀ j k, (x j).Rel (y k) (P.incl j ≫ₐ f ≫ₐ Q.proj k)
      (fun i => (P' i).incl j ≫ₐ g i ≫ₐ (Q' i).proj k)) :
    (sum P P' x).Rel (sum Q Q' y) f g := by
  rw [← sail_aid]
  exact sum_sail P P' x Q Q' y (fun _ _ => aid _) (fun j => by rw [map_aid]; exact .aid _)
    (by simp) fun j k => (h j k).sail

end LatticeModifications.Heart.Clasp
end OAI.NumberTheory.Langlands
