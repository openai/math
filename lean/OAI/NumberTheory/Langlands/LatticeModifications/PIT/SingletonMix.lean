module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Lapel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge

/-!
Singleton fee scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac Topology
open Supply Filter

theorem Lamp.Full.mix_gap {B : Bench} {p : Lamp B}
    {J : Type} [Fintype J] {E : J → B.N}
    {w : p.eye.Power} {X : J → p.C} {x : p.C}
    {a : (Lamp.mixer w E).fuse.Seam X x}
    {U V} {u v}
    (h : p.Full) (hu : a.Cut U u) (hv : a.Cut V v) :
    p.ν (u.defect v) = ∑ j, p.ν ((U j).defect (V j)) * B.rank (E j) := by
  exact (p.film.iso (hu.defect_iso hv).some).symm.trans (h.mix_ν ..)

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {x y : Qty} {m : I → Marker}

namespace Spin

variable {A : I → Tokens}

abbrev post (A : I → Tokens) (E : Battery M) : Batch M.N :=
  fun i => .single ⟨deg (A i), E i⟩

def dial (A : I → Tokens) (E : Battery M) (i : I) :
    Dial M i (post A E i) (fun _ : Unit => A i) (fun _ => E i) :=
  ⟨.refl _, fun _ => ⟨rfl,.refl _⟩⟩

theorem word_post (A : I → Tokens) (E : Battery M) i j :
    word ((post A E i).term j) = A i := word_of rfl

theorem swarm_post (E : Battery M) (a : Mark s x A m) (d : RoleSpare s.U A)
    (h : ∃ c, ∀ᶠ i in s.U.f, (M.bench i).rank (E i) * s.unit m i ≤ c) :
    Swarm s x (post A E) := by
  have e : (post A E).use = A := by
    funext i
    simp [Batch.use, word_post]
    change (Finset.univ.biUnion fun _ : Unit => A i) = A i
    ext
    simp
  refine ⟨⟨⟨_,a.width, .of_forall fun i j => ?_⟩,by rw [e]; exact a.allowed, by rw [e]; exact d⟩,a.white,?_⟩
  · dsimp only
    rw [word_post]
    exact ⟨rfl,rfl⟩
  obtain ⟨c,h⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [h,a.marked,a.gate] with i h f g
  refine ⟨fun _ => m i,fun j => ?_,?_⟩
  · rw [word_post]; exact ⟨f.1,f.2,g⟩
  · change ∑ _ : Unit, (M.bench i).rank (E i) * s.unit m i ≤ c
    simpa using h

theorem receipt_post (E : Battery M) {r} (a : Auth s A r) :
    Receipts.Valid s.U (p := post A E) (fun i _ => r i) := by
  filter_upwards [a] with i g j
  rw [word_post]; exact g

def reserve (M : Machine I) (s : Station I) (m : I → Marker) : Battery M :=
  fun i => ((M.bench i).has_rank (s.unit m i)⁻¹ (inv_nonneg.mpr ((s.s i).unit_pos _).le)).choose

theorem rank_reserve (M : Machine I) (s : Station I) (m : I → Marker) (i) :
    (M.bench i).rank (reserve M s m i) = (s.unit m i)⁻¹ :=
  ((M.bench i).has_rank _ (inv_nonneg.mpr ((s.s i).unit_pos _).le)).choose_spec

def FitsBattery (s : Station I) (X : Battery M) :=
  ∃ c, ∀ᶠ i in s.U.f, (M.bench i).rank (X i) ≤ c

theorem swarm_reserve (a : Mark s x A m) (d : RoleSpare s.U A) :
    Swarm s x (post A (reserve M s m)) :=
  swarm_post _ a d ⟨1, .of_forall fun i => by rw [rank_reserve,
    inv_mul_cancel₀ (show s.unit m i ≠ 0 from ((s.s i).unit_pos _).ne')]⟩

theorem FitsBattery.swarm {X : Battery M} (h : FitsBattery s X)
    (a : Mark s x A m) (d : RoleSpare s.U A) :
    Swarm s x (post A (fun i => X i ⊗ₒ reserve M s m i)) := by
  obtain ⟨c,h⟩ := h
  refine swarm_post _ a d ⟨c,?_⟩
  filter_upwards [h] with i h
  rw [Bench.rank_tensor,rank_reserve,mul_assoc,inv_mul_cancel₀ _,mul_one]
  · exact h
  · exact ((s.s i).unit_pos _).ne'

variable {P Q : Plate p}
variable {B : I → Tokens} {r t : ∀ i, Slip M i}

/-- General singleton test, witnesses exist locally. -/
theorem pulse (h : Tight s x y P Q) {E T : Battery M}
    (a : Swarm s x (post A E)) (b : Swarm s y (post B T))
    (ur : Auth s A r) (ut : Auth s B t)
    {Z : ∀ i, (p i).C} {u v : ∀ i, Sb (Z i)}
    (f : ∀ᶠ i in s.U.f,
      ∃ g : Mat (M.R i) (M.bench i).A (post A E i) (post B T i),
        (p i).ν ((((p i).eye.map (M.fire i g)).push (P.packet i _ (fun _ => r i))).defect
          (Q.packet i _ (fun _ => t i))) =
          (p i).ν ((u i).defect (v i)) / s.unit m i) :
    Ble s p m u v := by
  let h₀ (i) : Nonempty (Mat (M.R i) (M.bench i).A (post A E i) (post B T i)) := ⟨0⟩
  obtain ⟨g,e⟩ := s.U.eventually_exists.mp f
  exact Tendsto.congr' e (h a b g _ _ (receipt_post _ ur) (receipt_post _ ut))

end Spin

open Spin

variable {A B D : I → Tokens} {P Q : Plate p} {r t : ∀ i, Slip M i}

theorem Tight.put (h : Tight s x y P Q)
    (full : ∀ i, (p i).Full)
    (a : Mark s x A m) (b : Mark s y B m)
    (l : RoleSpare s.U A) (k : RoleSpare s.U B)
    (gain : ∀ᶠ i in s.U.f, deg (A i) + deg (D i) = deg (B i))
    (g : Coins M D) (ur : Auth s A r) (ut : Auth s B t) :
    Ble s p m
      (fun i => ((p i).eye.map (PIT.put M i (A i) (D i) (B i) (g i))).push
        (P.signed i (A i) (r i)))
      (fun i => Q.signed i (B i) (t i)) := by
  refine pulse h (swarm_reserve a l) (swarm_reserve b k) ur ut ?_
  filter_upwards [gain] with i d
  obtain ⟨w⟩ := (full i).runs
  let L := reserve M s m
  let s := dial A L i
  let z := dial B L i
  have ink := s.ink_paint z (D := fun _ => D i) (fun _ => g i) fun _ => d
  let br := (full i).bright
  refine ⟨_, ((full i).mix_gap ((ink.diagonal.arrow w).push
    (s.seam_cut w br P (fun _ => r i))) (z.seam_cut w br Q (fun _ => t i))).trans ?_⟩
  erw [Fintype.sum_unique, rank_reserve, div_eq_mul_inv]

theorem Tight.payload (h : Tight s x y P Q)
    (full : ∀ i, (p i).Full)
    (a : Mark s x A m) (b : Mark s y B m)
    (l : RoleSpare s.U A) (k : RoleSpare s.U B)
    (gain : ∀ᶠ i in s.U.f, deg (A i) + deg (D i) = deg (B i))
    {X Y} (lX : FitsBattery s X) (lY : FitsBattery s Y)
    (f : ∀ i, (M.bench i).Arr (X i) (M.V i (D i) ⊗ₒ Y i))
    (ur : Auth s A r) (ut : Auth s B t) :
    Ble s p m
      (fun i => ((p i).eye.map (Payload.act (M.bench i).A (f i)
        ((M.book i).mul (A i) (D i) (B i)))).push (P.signedWr i (A i) (r i) (X i)))
      (fun i => Q.signedWr i (B i) (t i) (Y i)) := by
  refine pulse h (lX.swarm a l) (lY.swarm b k) ur ut ?_
  filter_upwards [gain] with i d
  obtain ⟨w⟩ := (full i).runs
  let L := reserve M s m
  let s := dial A (fun i => X i ⊗ₒ L i) i
  let z := dial B (fun i => Y i ⊗ₒ L i) i
  have ink := s.writes_write z (D := fun _ => D i)
    (fun _ => Payload.wr (M.bench i).A (f i) _) fun _ => d
  let br := (full i).bright
  refine ⟨_, ((full i).mix_gap ((ink.lapel w).push
    (s.lapel_cut w br P (fun _ => r i))) (z.lapel_cut w br Q (fun _ => t i))).trans ?_⟩
  erw [Fintype.sum_unique, rank_reserve, div_eq_mul_inv]
  rfl

theorem Tight.kick (h : Tight s x y P Q)
    (full : ∀ i, (p i).Full)
    (a : Mark s x A m) (b : Mark s y (fun i => A i ∪ D i) m)
    (l : RoleSpare s.U A) (k : RoleSpare s.U (fun i => A i ∪ D i))
    (fits : Fits s A m D) (g : Coins M D) (ur : Auth s A r)
    (ut : Auth s (fun i => A i ∪ D i) t) :
    Ble s p m (fun i => (PIT.kick p (g i) (A i)).push (P.signed i (A i) (r i)))
      (fun i => Q.signed i (A i ∪ D i) (t i)) :=
  h.put full a b l k (fits.disj.mono fun _ d => (deg_union d).symm) g ur ut

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
