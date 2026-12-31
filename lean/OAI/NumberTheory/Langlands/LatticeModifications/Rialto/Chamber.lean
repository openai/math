module

public import OAI.NumberTheory.Langlands.LatticeModifications.Marker
public import OAI.NumberTheory.Langlands.FlagPoint.Split
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Changing one simple subspace of a full flag
A turn gives a rank-two projectivization on the chamber space (and
hence by pullback on any base with a chamber), with map to the next chamber,
classifying changes of chamber preserving every subspace but the indicated
one. The plane is simply the subquotient between its neighbors. The original
subspace gives a section.


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]

open Space Submodule

/-- Complete flags (descending). -/
def Hall (k : Type) [CommRing k] (n : ℕ) : Space k :=
  viaPoints (FlagB (warpBundle k n) (fun _ : Fin n => 1))
    (fun A => FlagPoint A (Fin n → A) (fun _ : Fin n => 1))
    fun _ => ⟨fun x => ⟨(), x⟩, fun x => x.2, fun _ => rfl, fun _ => rfl⟩

def gate (k : Type) [CommRing k] (n : ℕ) :
    Hall k n ⟶ FlagB (warpBundle k n) (fun _ : Fin n => 1) :=
  (viaIso ..).hom

structure Turn (n : ℕ) where
  index : ℕ
  bound : index + 2 ≤ n

namespace Turn

variable {A B : CommAlgCat.{0} k} {n : ℕ}

def before (t : Turn n) : Fin (n+1) := ⟨t.index, by have := t.bound; omega⟩
def seat (t : Turn n) : Fin (n+1) := ⟨t.index+1, by have := t.bound; omega⟩
def after (t : Turn n) : Fin (n+1) := ⟨t.index+2, by have := t.bound; omega⟩

lemma seat_val (t : Turn n) : t.seat.val = t.index + 1 := rfl
lemma before_val (t : Turn n) : t.before.val = t.index := rfl
lemma after_val (t : Turn n) : t.after.val = t.index + 2 := rfl

lemma zero_ne (t : Turn n) : 0 ≠ t.seat := by
  intro h
  simpa using (congrArg Fin.val h).trans (seat_val _)
lemma last_ne (t : Turn n) : Fin.last n ≠ t.seat := by
  intro h
  have e : n = t.index + 1 := (congrArg Fin.val h).trans (seat_val _)
  have := t.bound
  omega

lemma ps_one (v : Fin (n+1)) :
    Fin.partialSum (fun _ : Fin n => (1:ℕ)) v = v.val := by
  induction v using Fin.induction with
  | zero => rw [Fin.partialSum_zero]; rfl
  | succ v ih => rw [Fin.partialSum_succ, ih]; rfl


lemma hall_rank (x : Hall k n A) (v) : HasRank A ((Fin n → A) ⧸ x.F v) v.val :=
  ps_one v ▸ x.hasRank v

variable (t : Turn n)

def Agrees (x y : Hall k n A) : Prop :=
  ∀ v, v ≠ t.seat → x.F v = y.F v

abbrev porch (t : Turn n) : QC (Hall k n) :=
  (QC.pull (gate k n)).obj (FlagB.F _ _ t.before)

lemma diag (x : Hall k n A) : x.F t.after ≤ x.F t.before :=
  x.anti (show t.index ≤ t.index + 2 from by omega)

def step (x : Hall k n A) : QuotientPoint A (x.F t.before) 2 :=
  ⟨(x.F t.after).comap (x.F t.before).subtype, by
    have h := (hall_rank x _).subquot (hall_rank x _) (diag t x)
    simpa [before, after] using h⟩

lemma point_eq {M : Type} [AddCommGroup M] [Module A M] {r : ℕ}
    {p q : QuotientPoint A M r} (h : p.kernel ≤ q.kernel) : p = q := by
  apply QuotientPoint.ext
  apply le_antisymm h
  intro v hv
  have inj := p.hasRank.injective_of_surjective q.hasRank (factor_surjective h)
  have hz : p.kernel.mkQ v = 0 := inj (by rw [factor_mk, map_zero]; simpa)
  simpa using hz


abbrev boardRow (n : ℕ) (φ : A ⟶ B) :=
  (warpBundle k n).mapL φ (x := ()) rfl

lemma row_le (φ : A ⟶ B) (x : Hall k n A) (v) :
    x.F v ≤ (((Hall k n).map φ x).F v).comap (boardRow n φ) :=
  spanMap_le.mp le_rfl

def edge (t : Turn n) : Hall k n ⟶ Grass (porch t) 2 where
  app x := ⟨x, step t x⟩
  naturality := by
    intro A B φ x
    refine (Grass.map_eq_iff.mpr ⟨rfl, point_eq ?_⟩).symm
    rw [QuotientPoint.kernel_map, spanMap_le]
    exact fun _ hv => row_le φ x t.after hv

abbrev plane (t : Turn n) : QC (Hall k n) :=
  (QC.pull (edge t)).obj (Grass.Q _ _)

lemma rank : (plane t : QC (Hall k n)).HasRank 2 :=
  (Grass.hasRank_Q _ _).pull _

def planeQ : porch t ⟶ (plane t : QC (Hall k n)) :=
  (QC.pull (edge t)).map (Grass.q _ _)

abbrev floorMap (x : Hall k n A) :
    x.F t.before →ₗ[A] (plane t).obj x :=
  (planeQ t).appL x

lemma floor_surj (x : Hall k n A) : Function.Surjective (t.floorMap x) :=
  (step t x).kernel.mkQ_surjective

lemma floor_ker (x : Hall k n A) : (t.floorMap x).ker = (step t x).kernel :=
  ker_mkQ _

lemma rank_transfer {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {f : M →ₗ[A] N} (hf : Function.Surjective f) (p : Submodule A N) (r : ℕ) :
    HasRank A (M ⧸ p.comap f) r ↔ HasRank A (N ⧸ p) r := by
  have e := (p.mkQ.comp f).quotKerEquivOfSurjective (p.mkQ_surjective.comp hf)
  rw [← ker_mkQ p, ← LinearMap.ker_comp]
  rw [ker_mkQ]
  exact ⟨(·.equiv e), (·.equiv e.symm)⟩

variable {t} {x : Hall k n A} (q : QuotientPoint A ((plane t).obj x) 1)

def liftSeat : Submodule A (Fin n → A) :=
  (q.kernel.comap (t.floorMap x)).map (x.F t.before).subtype

lemma seat_le : liftSeat q ≤ x.F t.before := by
  rintro _ ⟨v, _, rfl⟩; exact v.2

lemma le_seat : x.F t.after ≤ liftSeat q := by
  intro z hz
  let v : x.F t.before := ⟨z, diag t x hz⟩
  have h : v ∈ (t.floorMap x).ker := by rw [floor_ker]; exact hz
  exact ⟨v, show t.floorMap x v ∈ q.kernel by rw [LinearMap.mem_ker.mp h]; exact zero_mem _, rfl⟩

lemma seat_rank :
    HasRank A ((Fin n → A) ⧸ liftSeat q) t.seat.val :=
  (hall_rank x t.before).map_nested
    ((rank_transfer (floor_surj t x) q.kernel 1).mpr q.hasRank)


def sit : Hall k n A := {
  F := fun v => if v = t.seat then liftSeat q else x.F v
  anti := by
    intro v w h
    have := t.before_val
    have := t.seat_val
    have := t.after_val
    dsimp only
    split <;> split
    · exact le_rfl
    · exact (seat_le q).trans (x.anti (by omega))
    · exact (x.anti (by omega)).trans (le_seat q)
    · exact x.anti h
  zero := by rw [ite_eq_right t.zero_ne, x.zero]
  last := by rw [ite_eq_right t.last_ne, x.last]
  hasRank := by
    intro v
    rw [ps_one]
    by_cases h : v = t.seat
    · subst v
      rw [ite_eq_left rfl]
      exact seat_rank q
    · rw [ite_eq_right h]
      exact hall_rank x v
}

lemma sit_here : (sit q).F t.seat = liftSeat q := ite_eq_left rfl

lemma sit_agrees : t.Agrees x (sit q) :=
  fun _ h => (ite_eq_right h).symm

lemma comap_seat : (liftSeat q).comap (x.F t.before).subtype =
    q.kernel.comap (t.floorMap x) :=
  by rw [liftSeat, comap_map_eq, ker_subtype, sup_bot_eq]

lemma sit_injective : Function.Injective (sit (t := t) (x := x)) := by
  intro q q' h
  have e := congrArg (fun y => ((y : Hall k n A).F t.seat).comap (x.F t.before).subtype) h
  rw [sit_here, sit_here, comap_seat, comap_seat] at e
  exact QuotientPoint.ext (comap_injective_of_surjective (floor_surj t x) e)

lemma sit_surj {y : Hall k n A} (h : t.Agrees x y) :
    ∃ q : QuotientPoint A ((plane t).obj x) 1, sit q = y := by
  have := t.before_val
  have := t.seat_val
  have := t.after_val
  have lo : x.F t.after ≤ y.F t.seat := by
    rw [h _ (by omega)]
    exact y.anti (by omega)
  have hi : y.F t.seat ≤ x.F t.before := by
    rw [h _ (by omega)]
    exact y.anti (by omega)
  let s := (y.F t.seat).comap (x.F t.before).subtype
  let p := s.map (t.floorMap x)
  have e : p.comap (t.floorMap x) = s := by
    dsimp only [p]
    rw [comap_map_eq, sup_eq_left, floor_ker]
    exact fun _ hv => lo hv
  have rp : HasRank A ((plane t).obj x ⧸ p) 1 := by
    rw [← rank_transfer (floor_surj t x), e]
    simpa [s, t.before_val, t.seat_val] using
      (hall_rank y _).subquot (hall_rank x _) hi
  refine ⟨⟨p, rp⟩, FlagPoint.ext (funext fun v => ?_)⟩
  by_cases hv : v = t.seat
  · subst v; rw [sit_here, liftSeat]
    change (p.comap _).map _ = _
    rw [e]
    dsimp only [s]
    rw [map_comap_subtype, inf_eq_right.mpr hi]
  · exact (sit_agrees _ _ hv).symm.trans (h _ hv)

lemma sit_map (φ : A ⟶ B) :
    sit (q.map ((plane t).isBC φ rfl)) = (Hall k n).map φ (sit q) := by
  symm
  apply FlagPoint.eq_of_le
  intro v
  change spanMap (boardRow n φ) ((sit q).F v) ≤ _
  by_cases hv : v = t.seat
  · subst v
    rw [sit_here, sit_here, spanMap_le]
    rintro _ ⟨m, hm, rfl⟩
    refine ⟨(porch t).map φ rfl m, ?_, rfl⟩
    change (planeQ t).app _ ((porch t).map φ rfl m) ∈ (q.map ((plane t).isBC φ rfl)).kernel
    erw [QC.Hom.naturality, QuotientPoint.kernel_map]
    exact mem_spanMap (m := (planeQ t).app x m) hm
  · rw [← sit_agrees q v hv, ← sit_agrees _ v hv]
    exact le_rfl

def turn (t : Turn n) : ProjB (plane t) ⟶ Hall k n where
  app a := sit a.pt
  naturality φ _ := sit_map _ φ

def still (t : Turn n) (x : Hall k n A) :
    QuotientPoint A ((plane t).obj x) 1 :=
  (sit_surj (t := t) (x := x) (y := x) (fun _ _ => rfl)).choose

lemma sit_still (t : Turn n) (x : Hall k n A) :
    sit (still t x) = x :=
  (sit_surj (t := t) (x := x) (y := x) (fun _ _ => rfl)).choose_spec

lemma still_map (φ : A ⟶ B) {y : Hall k n B} (h : (Hall k n).map φ x = y) :
    (still t x).map ((plane t).isBC φ h) = still t y := by
  subst y
  exact sit_injective (by rw [sit_map, sit_still, sit_still])

end Turn

namespace Hall

variable {A : CommAlgCat.{0} k} {n : ℕ}

def room (n : ℕ) : Hall k n A :=
  FlagPoint.split (Pi.basisFun A _) (.ofCardEq _ (by simp))

variable {E : Type} {w : List (Step n E)} (a : Mosaic w) (b : a.Block)

def coarse (v : b.val.Vertex) : Fin (n+1) :=
  ⟨Fin.partialSum b.val.wt v,
    Nat.lt_succ_iff.mpr ((FlagShape.le _ _).trans_eq (a.total _ b.property))⟩

def peek : Hall k n ⟶ b.val.patch k where
  app x := show FlagPoint .. from {
    F := fun v => x.F (coarse a b v)
    anti := fun _ _ h => x.anti (FlagShape.monotone _ h)
    zero := by
      rw [show coarse a b 0 = 0 from Fin.ext (Fin.partialSum_zero b.val.wt), x.zero]
    last := by
      rw [show coarse a b (Fin.last _) = Fin.last n from
        Fin.ext ((FlagShape.sum_last _).trans (a.total _ b.property)), x.last]
    hasRank := fun v => Turn.hall_rank x (coarse a b v)
  }
  naturality _ _ := rfl

end Hall

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
