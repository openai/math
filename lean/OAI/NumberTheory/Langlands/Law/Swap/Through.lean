module

public import OAI.NumberTheory.Langlands.Law.Load
import OAI.NumberTheory.Langlands.Law.Swap.Defect
import OAI.NumberTheory.Langlands.Law.Low

/-!
# Exchange through two representations

Given a binder realizing an exchange in one representation, it realizes
the same in a second with proportional ranks. Thus actions in that one,
even modulated by natural transformations, have similar ranks.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac

variable {C A : Ac.{0}} [Abel A] [Measured A] {x : C} {ι : Type}

def pairFee (F : AF C A) (V : Binder (copies Bool x)) (p : ι → Bool → Mor x x) (d : ℝ) : Prop :=
  (∀ s : Bool,
    let m := (len A).sb ((V.push (bipro.proj _ s)).cut F)
    (len A).sb (V.cut F) - m ≤ d ∧ len A (F x) - m ≤ d) ∧
  (∀ i, (len A).sb ((V.join (V.push (bipro.map (p i)))).cut F) - (len A).sb (V.cut F) ≤ d)

namespace pairFee

variable {F : AF C A} {V : Binder (copies Bool x)} {p : ι → Bool → Mor x x} {d : ℝ}

theorem frame {X : A} (e : IsoA (F x) X) {J : Twin X}
    (h : Binder.Reads F (F.biproFrame (fun _ => e)) V J)
    {q : ι → Bool → Mor X X} (hq : ∀ i s, F.Carries e e (p i s) (q i s)) :
    pairFee F V p d ↔ Full J d ∧ ∀ i, defect J (bipro.map (q i)) ≤ d := by
  refine and_congr (forall_congr' fun s => ?_) (forall_congr' fun i => ?_)
  · rw [h.mass,(h.push (F.carries_proj_bipro (fun _ => e) s)).mass,(len A).iso e]
    rfl
  · rw [h.mass,(h.join (h.push (F.carries_bipro_map _ _ (hq i)))).mass]
    rfl

theorem scale {B : Ac.{0}} [Abel B] [Measured B] {G : AF C B} {r}
    (h : pairFee F V p d) (hr : 0 ≤ r)
    (hs : ∀ {x y} (f : Mor x y), (len B).rk (G.map f) = r * (len A).rk (F.map f)) :
    pairFee G V p (r*d) := by
  have u := hs (aid x)
  simp only [AF.map_aid,Length.rk_aid] at u
  simp only [pairFee,Binder.len_scale _ hs,u,← mul_sub]
  exact ⟨fun s => ⟨mul_le_mul_of_nonneg_left (h.1 s).1 hr,
    mul_le_mul_of_nonneg_left (h.1 s).2 hr⟩, fun i => mul_le_mul_of_nonneg_left (h.2 i) hr⟩

private theorem fixed (W : Binder (copies Bool x)) (u : AT F F) :
    defect ((F.biproIso _).hom.push (W.cut F))
      (bipro.map fun _ => u.app x) ≤ 0 := by
  have e : u.app (copies Bool x) ≫ₐ (F.biproIso ..).hom =
      (F.biproIso ..).hom ≫ₐ bipro.map (fun _ => u.app x) :=
    bipro.ext_in fun i => by simp [u.natural]
  refine (defect_push _ _ _ _ e.symm).trans ?_
  rw [defect,sup_eq_left.mpr (Mor.push_le_iff.mpr (W.maps u)),sub_self]


private theorem fixed_sum {X : A} (J : Twin X) (z : ι → Bool → Mor X X)
    (h : ∀ i, defect J (bipro.map (z i)) ≤ d) (S : Finset ι) :
    defect J (bipro.map (fun s => ∑ i ∈ S, z i s)) ≤ S.card * d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [defect]
  | @insert i S n ih =>
    simp only [Finset.sum_insert n, bipro.map_add, Finset.card_insert_of_notMem n, Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
    exact (defect_add ..).trans ((add_le_add (h i) ih).trans_eq (add_comm ..))

theorem compare [Fintype ι] (h : pairFee F V p d) (u : ι → AT F F) :
    let r := fun s => (len A).rk (∑ i, (u i).app x ≫ₐ F.map (p i s))
    |r false - r true| ≤ (Fintype.card ι + 2 : ℝ) * d := by
  let J := (F.biproIso _).hom.push (V.cut F)
  have e : Binder.Reads F (F.biproFrame (fun _ => .refl _)) V J := by
    rw [Binder.Reads,AF.biproFrame_refl]
    exact ((F.biproIso _).hom_monic.pull_push _).symm
  obtain ⟨full,fee⟩ := (frame (q := fun i s => F.map (p i s)) _ e
    (fun _ _ => by simp [AF.Carries])).mp h
  let z i s := (u i).app x ≫ₐ F.map (p i s)
  let Z s := ∑ i, z i s
  have hz : defect J (bipro.map Z) ≤ Fintype.card ι * d :=
    fixed_sum J z (fun i => by
      unfold z
      rw [← bipro.map_seq_map]
      exact (defect_seq ..).trans ((add_le_add (fixed V (u i)) (fee i)).trans_eq (zero_add _)))
      Finset.univ
  change |(len A).rk (Z false) - (len A).rk (Z true)| ≤ _
  rw [abs_le]
  constructor
  · linarith only [(full.bounds Z true).1,(full.bounds Z false).2,hz]
  · linarith only [(full.bounds Z false).1,(full.bounds Z true).2,hz]

end pairFee
end OAI.NumberTheory.Langlands.Law.Swap

