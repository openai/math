module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.RideBalance
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Economy
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# Ride issuer

Take a viewport of width one broad enough to view the gear.
If the fleet is activated at each ride, this gives the economy contract.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Mirror Supply

def Ride.viewport {I : Type} (U : UFrame I) [U.CI] (g : I → Gear) : Viewport U where
  width _ := 1
  width_pos _ := zero_lt_one
  W i := max ((Viewport.one U).W i) (g i).c.W
  W_pos i := lt_of_lt_of_le ((Viewport.one U).W_pos i) (le_max_left _ _)
  wide _ := ((Viewport.one U).wide _).mono fun _ h => le_trans h (le_max_left _ _)

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  (H : Fleet R p) (fit : l.Quake → Prop) (P : Legend.Patch l)

namespace Ride

open CategoryTheory.Langlands

variable {H}
  {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {U : UFrame I} [U.CI] {V : ∀ i, Vocalist R p (C i)}
    {f : Face} {T : I → Terrain l y} {t : Terrain l y}
    {z : I → Badge → ℕ}
    {mask : Badges}
    (climate : Terrain.Climate U f T t)
    (fits : ∀ j ∈ f.slots, fit (t.venue.quake j))
    (valid : Terrain.On U f mask z)
    (member : ∀ i, H.Member (V i))
    (g : I → Gear)

def start : Ride H fit where
  y := y
  I := I
  U := U
  C := C
  q := V
  member := member
  f := f
  T := T
  t := t
  z := z
  mask := mask
  climate := climate
  fits := fits
  valid := valid
  v := viewport U g
  width _ := rfl

lemma start_allows : (start fit climate fits valid member g).Allows g :=
  Eventually.of_forall fun _ => le_max_right ..

end Ride

namespace Fleet

variable [Serre.Available.{0}]

structure Awake (T : Crystal.Tuning) : Prop where
  base (d : Ride H fit) : d.Base
  housed (d : Ride H fit) : d.Housed P T
  mix (d : Ride H fit) {Z σ} (L : Legend l d.y Z σ) : P.OpenAt L d.t.venue →
    (∃ A, d.ok Z A) → L.O.native.Mixable

variable {H fit P} {T : Crystal.Tuning}

private lemma engage (h : H.Awake fit P T) (d : Ride H fit)
    (ne : d.mask.Nonempty) {g} (allow : d.Allows g) :
    H.Business P d.U (fun i => (d.q i).vox) d.T d.t d.z d.mask g where
  valid := (h.base d).valid _ le_rfl
  rich _ _ site := fun ok _ deep => (h.base d).constant_price site le_rfl allow ok deep
  fiscal _ _ _ L s hl := by
    have e : d.ok _ d.mask := ⟨le_rfl, ne,s⟩
    exact (h.base d).ship_fiscal hl.honest e ((h.housed d L hl).fare e) allow

lemma Awake.economy (h : H.Awake fit P T) (rig : H.Rigorous) : H.Economy fit P := by
  intro y' I C _ _ _ _ _ _ _ _ _ U D f T' t z A climate fits valid member ne g
  have : U.CI := (valid.flight.big _ ne.choose_spec).ci
  choose V mem vox using fun i => rig.member (member i)
  rw [← show (fun i => (V i).vox) = D from funext vox]
  exact engage h (Ride.start fit climate fits valid mem g) ne (Ride.start_allows ..)

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
