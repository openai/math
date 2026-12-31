module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Flags
public import OAI.NumberTheory.Langlands.LatticeModifications.Return.ColengthOneCriterion

/-!
# Reduction in an interval

A lattice with reduction identified with coordinate space. Equivalence
between planes there and submodules of given colength in the one-step interval;
the latter are themselves lattices. The actual quotient modules correspond.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
open Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open Return

variable {k R V : Type} [Field k] [CommRing R] [AddCommGroup V] [Module R V]
    {q n i j : ℕ} {z : R} {π : R →+* k} {L M P : Submodule R V}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable (n z π L)

structure Interval where
  leg : Leg z π
  top : IsLattice z n L
  red : L →ₛₗ[π] (Fin n → k)
  surj : Surjective red
  ker (x : L) : red x = 0 ↔ x.val ∈ z • L

namespace Interval
variable {n z π L} (T : Interval n z π L)

def lift (U : Submodule k (Fin n → k)) : Submodule R V :=
  (U.comap T.red).map L.subtype

variable (U : Submodule k (Fin n → k))

lemma upper : T.lift U ≤ L := by rintro _ ⟨x,_,rfl⟩; exact x.property

lemma mem (x : L) : x.val ∈ T.lift U ↔ T.red x ∈ U := by
  refine ⟨?_, fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  obtain rfl : y = x := Subtype.ext e
  exact hy


lemma lower : z • L ≤ T.lift U := by
  intro x hx
  exact (T.mem U ⟨x,shrink_le z L hx⟩).mpr (by rw [(T.ker _).mpr hx]; exact U.zero_mem)

lemma le_iff (W) : T.lift U ≤ T.lift W ↔ U ≤ W := by
  constructor
  · intro h v hv; obtain ⟨x,rfl⟩ := T.surj v
    exact (T.mem W x).mp (h ((T.mem U x).mpr hv))
  · intro h
    exact Submodule.map_mono (Submodule.comap_mono h)

lemma inj : Injective T.lift :=
  fun _ _ e => le_antisymm ((T.le_iff ..).mp e.le) ((T.le_iff ..).mp e.ge)

lemma exists_lift (hl : z • L ≤ M) (hu : M ≤ L) : ∃ U, T.lift U = M := by
  have : RingHomSurjective π := ⟨T.leg.surjective⟩
  refine ⟨(M.comap L.subtype).map T.red,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,h,rfl⟩
    obtain ⟨y,hy,e⟩ := h
    have : x.val - y.val ∈ M := hl ((T.ker (x-y)).mp (by rw [map_sub,e,sub_self]))
    exact (M.sub_mem_iff_left hy).mp this
  · intro v hv
    let x : L := ⟨v,hu hv⟩
    exact (T.mem _ x).mpr ⟨x,hv,rfl⟩


lemma lattice_of_between (h : IsLattice z n L) (leg : Leg z π)
    (hl : z • L ≤ M) (hu : M ≤ L) : IsLattice z n M := by
  have := (h.hasRank.baseChange (isBC_toChange π L)).finite
  have m : IsModification z π (Module.finrank k (StepQuot π L M)) L M :=
    ⟨hu,fun _ hx => hl ⟨_,hx,rfl⟩,by
      simpa using HasRank.of_basis (Module.finBasis k (StepQuot π L M))⟩
  exact m.isLattice leg h

lemma lattice : IsLattice z n (T.lift U) :=
  lattice_of_between T.top T.leg (T.lower U) (T.upper U)

lemma length : colength L (T.lift U) = Module.finrank k ((Fin n → k) ⧸ U) := by
  let g := U.mkQ.comp T.red
  refine (of_surjection T.leg.surjective g (U.mkQ_surjective.comp T.surj)
    (fun x => (Submodule.Quotient.mk_eq_zero U).trans (T.mem U x).symm)).trans ?_
  rw [Module.length_eq_finrank]


variable (W : Submodule k (Fin n → k))

def cut : T.lift W →ₛₗ[π] W :=
  (T.red.comp (Submodule.inclusion (T.upper W))).codRestrict W
    (fun x => (T.mem W _).mp x.property)

/-- Reduction on subquotients in the interval. -/
def band : Band (T.lift U) (T.lift W) →ₛₗ[π] Band U W :=
  Submodule.mapQ _ _ (T.cut W) (fun x hx => (T.mem U ⟨x.1,T.upper W x.2⟩).mp hx)

lemma band_bijective : Bijective (T.band U W) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x; obtain ⟨x,rfl⟩ := Band.surj_mk x
    change Band.mk _ _ (T.cut W x) = 0 → _
    rw [Band.mk_eq,Band.mk_eq]
    exact (T.mem U ⟨x.1,T.upper W x.2⟩).mpr
  · intro y; obtain ⟨⟨y,hy⟩,rfl⟩ := Band.surj_mk y
    obtain ⟨x,rfl⟩ := T.surj y
    exact ⟨Band.mk _ _ ⟨x.1,(T.mem W x).mpr hy⟩,rfl⟩


abbrev Planes (k : Type) [Field k] (n i : ℕ) :=
  Plane k n i (CommAlgCat.of k k)

/-- Identify planes with lattices. -/
def lat (x : Planes k n i) := T.lift x.kernel

lemma lat_length (x : Planes k n i) : colength L (T.lat x) = i := by
  have h : HasRank k ((Fin n → k) ⧸ x.kernel) i := x.hasRank
  rw [lat,length,h.finrank]

lemma lat_injective : Injective (T.lat (i := i)) :=
  fun _ _ e => QuotientPoint.ext (T.inj e)

lemma range_lat :
    M ∈ Set.range (T.lat (i := i)) ↔ z • L ≤ M ∧ M ≤ L ∧ colength L M = i := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨T.lower _,T.upper _, T.lat_length x⟩
  · rintro ⟨hl,hu,e⟩
    obtain ⟨U,rfl⟩ := T.exists_lift hl hu
    rw [length] at e
    have en : Module.finrank k ((Fin n → k) ⧸ U) = i := by exact_mod_cast e
    have h : HasRank k ((Fin n → k) ⧸ U) i := by
      simpa [en] using HasRank.of_basis (Module.finBasis k ((Fin n → k) ⧸ U))
    exact ⟨⟨U,h⟩,rfl⟩

end Interval
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Two.Interval


variable {n z π L} {σ : R ≃+* R} {f : V ≃ₛₗ[(σ : R →+* R)] V}

structure Portrait (q n : ℕ) (z : R) (π : R →+* k) (L : Submodule R V)
    (f : V ≃ₛₗ[(σ : R →+* R)] V) extends Interval n z π L where
  stable : turn f L = L
  power (x y : L) (e : f x.val = y.val) : red y = fun i => (red x i)^q

namespace Portrait

variable [Power k q] (T : Portrait q n z π L f)

lemma lat_turn (x : Planes k n i) : turn f (T.lat x) = T.lat ((F q).app x) := by
  let y := (F q).app x
  have le : turn f (T.lat x) ≤ T.lat y := by
    rintro _ ⟨v,hv,rfl⟩
    let a : L := ⟨v,T.upper _ hv⟩
    let b : L := ⟨f v,T.stable.le ⟨_,a.2,rfl⟩⟩
    refine (T.mem y.kernel b).mpr ?_
    rw [T.power a b rfl]
    exact map_le (f := Two.power q _) (U := x) rfl ((T.mem _ a).mp hv)
  have c := colength_turn (L := L) (M := T.lat x) f
  rw [T.stable,add le (show T.lat y ≤ L from T.upper _), T.lat_length,T.lat_length] at c
  exact le.antisymm (zero.mp
    (ENat.add_left_injective_of_ne_top (by simp) (c.symm.trans (zero_add _).symm)))

lemma rational (x : Planes k n i) :
    turn f (T.lat x) = T.lat x ↔ (F q).app x = x := by
  rw [lat_turn,T.toInterval.lat_injective.eq_iff]

def step (M P : Submodule R V) : Prop :=
  P ≤ M ∧ colength M P = 1

omit [Power k q] in
lemma step_iff (x : Planes k n i) (y : Planes k n (i+1)) :
    step (T.lat x) (T.lat y) ↔ y.kernel ≤ x.kernel := by
  rw [← T.le_iff]
  change _ ↔ T.lat y ≤ T.lat x
  refine ⟨fun h => h.1, fun le => ⟨le, ?_⟩⟩
  have c := add le (show T.lat x ≤ L from T.upper _)
  rw [T.lat_length,T.lat_length,Nat.cast_add,Nat.cast_one,add_comm _ 1] at c
  exact ENat.add_left_injective_of_ne_top (by simp) c.symm

theorem minus_iff (x : Planes k n i) (y : Planes k n (i+1)) :
    (minus k q n i).mem (x,y) ↔ step (T.lat x) (T.lat y) ∧ step (turn f (T.lat x)) (T.lat y) := by
  rw [T.lat_turn,T.step_iff,T.step_iff]
  rfl

theorem plus_iff (x : Planes k n (i+1)) (s : Planes k n i) :
    (plus k q n (i+1)).mem (x,s) ↔
      step (T.lat s) (T.lat x) ∧ step (T.lat s) (turn f (T.lat x)) := by
  rw [T.lat_turn,T.step_iff,T.step_iff]
  rfl


theorem of_pair (hp : z • L ≤ P) (hm : M ≤ L)
    (h : step M P) (h' : step (turn f M) P) :
    ∃ i < n, ∃ (x : Planes k n i) (y : Planes k n (i+1)),
      T.lat x = M ∧ T.lat y = P ∧ (minus k q n i).mem (x,y) := by
  have c := shrink T.leg T.top
  rw [add hp (h.1.trans hm),add h.1 hm,h.2] at c
  have b : 1 + colength L M ≤ n := c ▸ le_add_self ..
  have fin : colength L M ≠ ⊤ := by intro e; rw [e] at b; simp at b
  let i := (colength L M).toNat
  have e : colength L M = i := (ENat.natCast_toNat fin).symm
  have v : colength L P = ((i+1 : ℕ) : ℕ∞) := by
    rw [add h.1 hm,h.2,e,Nat.cast_add,Nat.cast_one,add_comm]
  obtain ⟨x,ex⟩ := T.range_lat.mpr ⟨hp.trans h.1,hm,e⟩
  obtain ⟨y,ey⟩ := T.range_lat.mpr ⟨hp,h.1.trans hm,v⟩
  rw [e, add_comm] at b
  exact ⟨i,show i+1 ≤ n by exact_mod_cast b, x,y,ex,ey,
    (T.minus_iff x y).mpr (by rw [ex,ey]; exact ⟨h,h'⟩)⟩

end Portrait
end OAI.NumberTheory.Langlands.LatticeModifications.Two
