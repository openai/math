module

public import OAI.NumberTheory.ShaFiniteness.Seed.Distance
public import OAI.NumberTheory.ShaFiniteness.Pad.Iso
public import OAI.NumberTheory.ShaFiniteness.Twist.Defs
import OAI.NumberTheory.ShaFiniteness.Twist.Basic
import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# Local markings
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

variable {ι : Type*} {E : Geo} {p : Nat.Primes}
  {A : Pad p → ι → Pt} {K L : Amb} {e d : Pad p} {g : AutC}

lemma dst_auto (h : PadIso e d g) (E : Geo) (P Q : Pt) :
    dst E d (E.auto g P) (E.auto g Q) = dst E e P Q := by
  rw [dst,dst,← map_sub,h.rho]

/-- A family of distinct marks (one family for each e), over K. -/
structure Marks (E : Geo) (K : Amb) (A : Pad p → ι → Pt) : Prop where
  defined (e : Pad p) (i) : A e i ∈ Defined E (K ⊔ padQ e)
  sep (e : Pad p) : Pairwise (fun i j => dst E e (A e i) (A e j) = 1)
  auto {e d : Pad p} {g : AutC} (hg : Fixes g K) (hi : PadIso e d g) (i) : E.auto g (A e i) = A d i

lemma Marks.mono (h : Marks E K A) (hKL : K ≤ L) : Marks E L A where
  defined e i := Defined.mono (sup_le_sup_right hKL _) (h.defined e i)
  sep := h.sep
  auto hg hi i := h.auto (hg.mono hKL) hi i

lemma Marks.dst_auto (h : Marks E K A) (hg : Fixes g K) (hi : PadIso e d g) (P i) :
    dst E d (E.auto g P) (A d i) = dst E e P (A e i) := by
  rw [← h.auto hg hi, Seed.dst_auto hi]

/-- Concrete marks. `m` will be D or 1 for ordinary points or switches,
respectively; `t` runs over requested torsion offsets (0 or 0 and τ). -/
def pins (T : Twist E) (U : Pt) (m : ℕ) (t : ι → Pt) (e : Pad p) (i : ι) :=
  m • (T.ctr e - U) + t i

variable {T : Twist E} {U : Pt} {t : ι → Pt}

lemma auto_pins (hi : PadIso e d g) (m : ℕ) (i) (ht : E.auto g (t i) = t i) :
    E.auto g (pins T U m t e i) =
      pins T U m t d i + m • (U - T.twist g U) := by
  rw [pins,pins,map_add,map_nsmul,ht,← T.sub_twist,T.twist_ctr_eq hi]
  simp only [smul_sub]
  abel

lemma marks_pins (hU : T.Defined K U) (m : ℕ)
    {D : ℕ} (hp : ¬ p.val ∣ D) (hg : grid D ≤ Defined E K)
    (hti : Function.Injective t) (ht : ∀ i, t i ∈ grid D) :
    Marks E K (pins (p := p) T U m t) where
  defined e i :=
    (Defined E _).add_mem ((Defined E _).nsmul_mem
      (((T.defined_ctr e).mono le_sup_right).sub (hU.mono le_sup_left)) _)
      (Defined.mono le_sup_left (hg (ht i)))
  sep e := by
    intro i j ne
    rw [dst,pins,pins,add_sub_add_left_eq_sub]
    exact E.rho_grid_unit _ ((World.v_nat_unit ..).mpr hp)
      ((grid D).sub_mem (ht i) (ht j)) (sub_ne_zero.mpr (hti.ne ne))
  auto hf hi i := by
    rw [auto_pins hi _ _ (hg (ht i) _ hf), hU _ hf, sub_self, smul_zero, add_zero]

end Seed
end OAI.NumberTheory.ShaFiniteness
