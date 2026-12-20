module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Dense

/-!
# Reflecting a lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tower.Hom
open Stage Filter
variable {D : Stage} {M : D.Motion} {T S : Tower M}

def Reflects (f : T ⟶ₜ S) (L : T.Lat) (K : S.Lat) : Prop :=
  ∀ x, f x ∈ K ↔ x ∈ L

variable {f : T ⟶ₜ S} {L : T.Lat} {K : S.Lat}

/-- Certify reflection testing each finite depth. -/
theorem Sends.reflects (hf : f.Sends L K)
    (h : ∀ d, 0 ≤ d → ∀ x ∈ L, f x ∈ K.down d → x ∈ L.down d) :
    f.Reflects L K := by
  intro x
  refine ⟨fun hx => ?_,fun e => hf e⟩
  obtain ⟨a,xa,ha⟩ := ((L.ev_mem_down x).and (eventually_le_atBot 0)).exists
  obtain ⟨y,hy,rfl⟩ := Lat.mem_down.mp xa
  rw [f.map_roll] at hx
  have t : f y ∈ K.down (-a) := by
    rw [← Lat.roll_mem_down (s:=a),Lat.down_down,neg_add_cancel, Lat.down_zero]
    exact hx
  have := h _ (neg_nonneg.mpr ha) _ hy t
  rwa [← Lat.roll_mem_down (s:=a),Lat.down_down,neg_add_cancel, Lat.down_zero] at this

namespace Reflects

theorem down (h : f.Reflects L K) (d) :
    f.Reflects (L.down d) (K.down d) := by
  intro x
  obtain ⟨x,rfl⟩ := (T.roll d).surjective x
  rw [f.map_roll,Lat.roll_mem_down,Lat.roll_mem_down,h x]

theorem injective (h : f.Reflects L K) : Function.Injective f := by
  intro x y e
  apply sub_eq_zero.mp
  exact L.sep_down fun b => (h.down b _).mp (by simp [e])

def range (h : f.Reflects L K) : S.Sub where
  sg := f.toAdd.range
  rolls := by
    rintro s _ ⟨x,rfl⟩
    exact ⟨_,f.map_roll ..⟩
  adm a b := by
    obtain ⟨d,k⟩ := ((S.tail a).ev_le_down K).exists
    obtain ⟨c,l⟩ := (L.down d).upper
    refine (Adm.top.project ((Reads.see a b).pre f.safe) c).congr (fun _ => ?_)
    constructor
    · rintro ⟨x,_,_,e⟩
      exact ⟨_,⟨x,rfl⟩,e⟩
    · rintro ⟨⟨y,hy⟩,⟨x,rfl⟩,e⟩
      exact ⟨⟨x,l ((h.down d x).mp (k hy))⟩, trivial,hy,e⟩
  closed y t := by
    have e (n : ℕ) : ∃ x, y - f x ∈ K.down n := by
      obtain ⟨a,k⟩ := (K.down n).lower
      obtain ⟨_,⟨x,rfl⟩,hy⟩ := t a
      exact ⟨x,k hy⟩
    choose x hx using e
    have step (n : ℕ) : x (n+1) - x n ∈ L.down n := by
      rw [← h.down, map_sub]
      simpa using (K.down n).sub_mem (hx n)
        (K.down_anti (Nat.cast_le.mpr n.le_succ) (hx (n+1)))
    obtain ⟨u,hu⟩ := L.complete x step
    refine ⟨u, show f u = y from sub_eq_zero.mp (K.sep_down fun b => ?_)⟩
    obtain ⟨n,hn⟩ := exists_nat_gt b
    apply K.down_anti hn.le
    simpa using (K.down n).sub_mem ((h.down n _).mpr (hu n)) (hx n)

theorem mem_range (h : f.Reflects L K) {y} : y ∈ h.range ↔ ∃ x, f x = y := Iff.rfl

end OAI.NumberTheory.ShaFiniteness.Tower.Hom.Reflects
