module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.CompleteBackground
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.CenterMap

/-!
# Auxiliary stabilization (single cloud)

`AuxiliaryCompletion C S A`: `Hall C A` extended by approximation after padding
with auxiliary registers in `S` at the reference origin. Closed
subspace of the ambient system at A. `Dome`: centered salon;
`MaskedCompletion` restricts to mask registers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]

/-- Reference points in Hall. -/
def lobby (C : PriceSystem ι) : StillBase (Hall C) :=
  ⟨hallO C, Hall.hallO_pair C⟩

def AuxiliaryCompletion (C : PriceSystem ι) (S : Mask (Safe C.mood)) : Safe C.mood → Type 1 :=
  (gallery C).Slot S (lobby C)

namespace AuxiliaryCompletion

variable {C : PriceSystem ι} {S T : Mask (Safe C.mood)} {A B : Safe C.mood}

section

local notation "Y" => Gallery.Slot (gallery C) S (lobby C)

instance : Nonempty (AuxiliaryCompletion C S A) :=
  show Nonempty (Y A) from inferInstance

instance : MetricSpace (AuxiliaryCompletion C S A) :=
  show MetricSpace (Y A) from inferInstance

instance : Lattice (AuxiliaryCompletion C S A) :=
  show Lattice (Y A) from inferInstance

instance : Book (AuxiliaryCompletion C S A) :=
  show Book (Y A) from inferInstance

instance : OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (AuxiliaryCompletion C S A) :=
  show OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (Y A) from inferInstance

instance : Priced (AuxiliaryCompletion C S A) :=
  show Priced (Y A) from inferInstance

instance : CompleteSpace (AuxiliaryCompletion C S A) :=
  show CompleteSpace (Y A) from inferInstance

instance : Wires (R := no_index (Safe C.mood)) (AuxiliaryCompletion C S) :=
  show Wires Y from inferInstance

instance : LatticeAction (R := no_index (Safe C.mood)) (AuxiliaryCompletion C S) :=
  show LatticeAction Y from inferInstance

instance : IsometricGates (R := no_index (Safe C.mood)) (AuxiliaryCompletion C S) :=
  show IsometricGates Y from inferInstance

instance : Anchor (R := no_index (Safe C.mood)) (AuxiliaryCompletion C S) :=
  show Anchor Y from inferInstance

end

def view (x : AuxiliaryCompletion C S A) : (gallery C).Y A := x.val

lemma admits (x : AuxiliaryCompletion C S A) : (gallery C).Admits S (lobby C) x.view := x.property

lemma view_injective : Function.Injective (view (A := A) (S := S)) := fun _ _ => Subtype.ext

lemma mem_range {y : (gallery C).Y A} :
    y ∈ Set.range (view (S := S)) ↔ (gallery C).Admits S (lobby C) y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact x.admits
  · intro h
    exact ⟨⟨y,h⟩,rfl⟩

@[simp] lemma dist_view (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    dist (view x) (view y) = dist x y := rfl

lemma isometry_view : Isometry (view (C := C) (A := A) (S := S)) :=
  Isometry.of_dist_eq dist_view

@[fun_prop] lemma continuous_view : Continuous (view (C := C) (A := A) (S := S)) :=
  isometry_view.continuous

@[simp] lemma view_chord (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) (t) :
    view (chord x y t) = chord (view x) (view y) t :=
  isometry_view.map_chord x y t

@[simp] lemma view_vac :
    view (vac (X := AuxiliaryCompletion C S)) = vac := rfl

@[simp] lemma view_run (g : A ⇝ B) (x : AuxiliaryCompletion C S A) :
    view (run g x) = run g (view x) := rfl

@[simp] lemma view_pack (x : AuxiliaryCompletion C S A) (z : AuxiliaryCompletion C S B) :
    view (x ⊠ z) = view x ⊠ view z := rfl

@[simp] lemma vol_view (x : AuxiliaryCompletion C S A) :
    vol (view x) = vol x := rfl

@[simp] lemma view_sup (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    view (x ⊔ y) = view x ⊔ view y := rfl

@[simp] lemma view_inf (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    view (x ⊓ y) = view x ⊓ view y := rfl

@[simp] lemma view_shift (x : AuxiliaryCompletion C S A) (s : ℝ) :
    view (shift x s) = shift (view x) s := rfl

@[simp] lemma call_view (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    call (view x) (view y) = call x y := rfl

@[simp] lemma balanced_view (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    Balanced (view x) (view y) ↔ Balanced x y := Iff.rfl

section Put
variable (S)

def put (x : Hall C A) : AuxiliaryCompletion C S A := (gallery C).put S (lobby C) x

@[simp] lemma view_put (x : Hall C A) : (put S x).view = (gallery C).send x := rfl

@[simp] lemma dist_put (x : Hall C A) (y : Hall C A) :
    dist (put S x) (put S y) = dist x y :=
  (gallery C).dist_put S (lobby C) x y

lemma isometry_put : Isometry (put S (C := C) (A := A)) :=
  Isometry.of_dist_eq (dist_put S)

@[fun_prop] lemma continuous_put : Continuous (put S (C := C) (A := A)) :=
  (isometry_put S).continuous

@[simp] lemma put_chord (x : Hall C A) (y : Hall C A) (t) :
    put S (chord x y t) = chord (put S x) (put S y) t :=
  (isometry_put S).map_chord x y t

@[simp] lemma put_vac :
    put S (vac (X := Hall C)) = vac :=
  (gallery C).put_vac S (lobby C)

@[simp] lemma put_run (g : A ⇝ B) (x : Hall C A) :
    put S (run g x) = run g (put S x) :=
  (gallery C).put_run S (lobby C) g x

@[simp] lemma put_pack (x : Hall C A) (z : Hall C B) :
    put S (x ⊠ z) = put S x ⊠ put S z :=
  (gallery C).put_pack S (lobby C) x z

@[simp] lemma vol_put (x : Hall C A) :
    vol (put S x) = vol x :=
  (gallery C).vol_put S (lobby C) x

@[simp] lemma put_sup (x : Hall C A) (y : Hall C A) :
    put S (x ⊔ y) = put S x ⊔ put S y :=
  (gallery C).put_sup S (lobby C) x y

@[simp] lemma put_inf (x : Hall C A) (y : Hall C A) :
    put S (x ⊓ y) = put S x ⊓ put S y :=
  (gallery C).put_inf S (lobby C) x y

@[simp] lemma put_shift (x : Hall C A) (s : ℝ) :
    put S (shift x s) = shift (put S x) s :=
  (gallery C).put_shift S (lobby C) x s

@[simp] lemma call_put (x : Hall C A) (y : Hall C A) :
    call (put S x) (put S y) = call x y :=
  (gallery C).call_put S (lobby C) x y

@[simp] lemma balanced_put (x : Hall C A) (y : Hall C A) :
    Balanced (put S x) (put S y) ↔ Balanced x y :=
  (gallery C).balanced_put S (lobby C) x y

end Put

variable (h : S ≤ T)

def widen (x : AuxiliaryCompletion C S A) : AuxiliaryCompletion C T A := ⟨x.view, x.admits.mono h⟩

@[simp] lemma view_widen (x : AuxiliaryCompletion C S A) : (widen h x).view = x.view := rfl

@[simp] lemma widen_put (x : Hall C A) : widen h (put S x) = put T x := rfl

@[simp] lemma dist_widen (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    dist (widen h x) (widen h y) = dist x y := rfl

lemma isometry_widen : Isometry (widen h (C := C) (A := A)) :=
  Isometry.of_dist_eq (dist_widen h)

@[fun_prop] lemma continuous_widen : Continuous (widen h (C := C) (A := A)) :=
  (isometry_widen h).continuous

@[simp] lemma widen_chord (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) (t) :
    widen h (chord x y t) = chord (widen h x) (widen h y) t :=
  (isometry_widen h).map_chord x y t

@[simp] lemma widen_vac :
    widen h (vac (X := AuxiliaryCompletion C S)) = vac := rfl

@[simp] lemma widen_run (g : A ⇝ B) (x : AuxiliaryCompletion C S A) :
    widen h (run g x) = run g (widen h x) := rfl

@[simp] lemma widen_pack (x : AuxiliaryCompletion C S A) (z : AuxiliaryCompletion C S B) :
    widen h (x ⊠ z) = widen h x ⊠ widen h z := rfl

@[simp] lemma vol_widen (x : AuxiliaryCompletion C S A) :
    vol (widen h x) = vol x := rfl

@[simp] lemma widen_sup (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    widen h (x ⊔ y) = widen h x ⊔ widen h y := rfl

@[simp] lemma widen_inf (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    widen h (x ⊓ y) = widen h x ⊓ widen h y := rfl

@[simp] lemma widen_shift (x : AuxiliaryCompletion C S A) (s : ℝ) :
    widen h (shift x s) = shift (widen h x) s := rfl

@[simp] lemma call_widen (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    call (widen h x) (widen h y) = call x y := rfl

@[simp] lemma balanced_widen (x : AuxiliaryCompletion C S A) (y : AuxiliaryCompletion C S A) :
    Balanced (widen h x) (widen h y) ↔ Balanced x y := Iff.rfl

variable (C S) in
def o (A : Safe C.mood) : AuxiliaryCompletion C S A := put S (hallO C A)

lemma base_eq : basePt A = o C S A := rfl

lemma put_hallO : put S (hallO C A) = o C S A := rfl

lemma vac_eq : vac = o C S unitR := (put_vac S).symm

lemma o_pair : o C S (A ◇ B) = o C S A ⊠ o C S B :=
  Anchor.base_pair (X := AuxiliaryCompletion C S) ..

@[simp] lemma widen_o : widen h (o C S A) = o C T A := rfl

@[simp] lemma vol_o : vol (o C S A) = 0 :=
  (vol_put S _).trans (vol_zoneO ..)

lemma approx (x : AuxiliaryCompletion C S A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, S.ok B ∧ ∃ y : Hall C (A ◇ B), dist (x ⊠ o C S B) (put S y) < ε :=
  x.admits hε

lemma approx_many {σ : Type*} [Finite σ] {A : σ → Safe C.mood}
    (x : ∀ i, AuxiliaryCompletion C S (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, S.ok B ∧ ∃ y : ∀ i, Hall C (A i ◇ B),
      ∀ i, dist (x i ⊠ o C S B) (put S (y i)) < ε :=
  Gallery.approx_many (fun i => (x i).admits) hε

end AuxiliaryCompletion

namespace AuxiliaryCompletion

variable {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
variable {S : Mask (Safe b.arch)} {A B : Safe b.arch}

def cell (x : AuxiliaryCompletion (.arch b s p) S A) : Stable (Cell (b.env s p)) A.post := x.view

lemma mem_range_cell {y : Stable (Cell (b.env s p)) A.post} :
    y ∈ Set.range (cell (S := S) (A := A)) ↔
      (gallery (.arch b s p)).Admits S (lobby _) y :=
  mem_range

@[simp] lemma cell_put (x : Hall (.arch b s p) A) : (put S x).cell = Stable.pure x.toCell := rfl

@[simp] lemma dist_cell (x : AuxiliaryCompletion (.arch b s p) S A) (y : AuxiliaryCompletion (.arch b s p) S A) :
    dist (cell x) (cell y) = dist x y := rfl

lemma isometry_cell : Isometry (cell (s := s) (p := p) (S := S) (A := A)) :=
  Isometry.of_dist_eq dist_cell

@[fun_prop] lemma continuous_cell : Continuous (cell (s := s) (p := p) (S := S) (A := A)) :=
  isometry_cell.continuous

@[simp] lemma cell_chord (x : AuxiliaryCompletion (.arch b s p) S A) (y : AuxiliaryCompletion (.arch b s p) S A) (t) :
    cell (chord x y t) = chord (cell x) (cell y) t :=
  isometry_cell.map_chord x y t

@[simp] lemma cell_vac :
    cell (vac (X := AuxiliaryCompletion (.arch b s p) S)) = vac := rfl

@[simp] lemma cell_run (g : A ⇝ B) (x : AuxiliaryCompletion (.arch b s p) S A) :
    cell (run g x) = run g.toDoor (cell x) := rfl

@[simp] lemma cell_pack (x : AuxiliaryCompletion (.arch b s p) S A) (z : AuxiliaryCompletion (.arch b s p) S B) :
    cell (x ⊠ z) = cell x ⊠ cell z := rfl

@[simp] lemma vol_cell (x : AuxiliaryCompletion (.arch b s p) S A) :
    vol (cell x) = vol x := rfl

@[simp] lemma cell_sup (x : AuxiliaryCompletion (.arch b s p) S A) (y : AuxiliaryCompletion (.arch b s p) S A) :
    cell (x ⊔ y) = cell x ⊔ cell y := rfl

@[simp] lemma cell_inf (x : AuxiliaryCompletion (.arch b s p) S A) (y : AuxiliaryCompletion (.arch b s p) S A) :
    cell (x ⊓ y) = cell x ⊓ cell y := rfl

@[simp] lemma cell_shift (x : AuxiliaryCompletion (.arch b s p) S A) (s : ℝ) :
    cell (shift x s) = shift (cell x) s := rfl

@[simp] lemma call_cell (x : AuxiliaryCompletion (.arch b s p) S A) (y : AuxiliaryCompletion (.arch b s p) S A) :
    call (cell x) (cell y) = call x y := rfl

@[simp] lemma balanced_cell (x : AuxiliaryCompletion (.arch b s p) S A) (y : AuxiliaryCompletion (.arch b s p) S A) :
    Balanced (cell x) (cell y) ↔ Balanced x y := Iff.rfl

end AuxiliaryCompletion

abbrev Dome (C : PriceSystem ι) (S : Mask (Safe C.mood)) : Safe C.mood → Type 1 :=
  CoreState (AuxiliaryCompletion C S)

namespace Dome
variable {C : PriceSystem ι} {S T : Mask (Safe C.mood)} {A B : Safe C.mood}

section Put
variable (S)

def put (x : CoreState (Hall C) A) : Dome C S A :=
  ⟨AuxiliaryCompletion.put S x.val, (AuxiliaryCompletion.balanced_put S _ _).mpr x.balanced⟩

@[simp] lemma val_put (x : CoreState (Hall C) A) : (put S x).val = AuxiliaryCompletion.put S x.val := rfl

@[simp] lemma dist_put (x : CoreState (Hall C) A) (y : CoreState (Hall C) A) :
    dist (put S x) (put S y) = dist x y :=
  AuxiliaryCompletion.dist_put S x.val y.val

lemma isometry_put : Isometry (put S (C := C) (A := A)) :=
  Isometry.of_dist_eq (dist_put S)

@[fun_prop] lemma continuous_put : Continuous (put S (C := C) (A := A)) :=
  (isometry_put S).continuous

@[simp] lemma put_chord (x : CoreState (Hall C) A) (y : CoreState (Hall C) A) (t) :
    put S (chord x y t) = chord (put S x) (put S y) t :=
  (isometry_put S).map_chord x y t

@[simp] lemma put_vac :
    put S (vac (X := CoreState (Hall C))) = vac :=
  CoreState.val_injective (AuxiliaryCompletion.put_vac S)

@[simp] lemma put_run (g : A ⇝ B) (x : CoreState (Hall C) A) :
    put S (run g x) = run g (put S x) :=
  CoreState.val_injective (AuxiliaryCompletion.put_run S g x.val)

@[simp] lemma put_pack (x : CoreState (Hall C) A) (z : CoreState (Hall C) B) :
    put S (x ⊠ z) = put S x ⊠ put S z :=
  CoreState.val_injective (AuxiliaryCompletion.put_pack S x.val z.val)

end Put

variable (h : S ≤ T)

def widen (x : Dome C S A) : Dome C T A :=
  ⟨AuxiliaryCompletion.widen h x.val, (AuxiliaryCompletion.balanced_widen h _ _).mpr x.balanced⟩

@[simp] lemma val_widen (x : Dome C S A) : (widen h x).val = AuxiliaryCompletion.widen h x.val := rfl

@[simp] lemma widen_put (x : CoreState (Hall C) A) : widen h (put S x) = put T x := rfl

@[simp] lemma dist_widen (x : Dome C S A) (y : Dome C S A) :
    dist (widen h x) (widen h y) = dist x y := rfl

lemma isometry_widen : Isometry (widen h (C := C) (A := A)) :=
  Isometry.of_dist_eq (dist_widen h)

@[fun_prop] lemma continuous_widen : Continuous (widen h (C := C) (A := A)) :=
  (isometry_widen h).continuous

@[simp] lemma widen_chord (x : Dome C S A) (y : Dome C S A) (t) :
    widen h (chord x y t) = chord (widen h x) (widen h y) t :=
  (isometry_widen h).map_chord x y t

@[simp] lemma widen_vac :
    widen h (vac (X := Dome C S)) = vac := rfl

@[simp] lemma widen_run (g : A ⇝ B) (x : Dome C S A) :
    widen h (run g x) = run g (widen h x) := rfl

@[simp] lemma widen_pack (x : Dome C S A) (z : Dome C S B) :
    widen h (x ⊠ z) = widen h x ⊠ widen h z := rfl

variable (C S) in
def o (A : Safe C.mood) : Dome C S A := CoreState.origin _ _

@[simp] lemma val_o : (o C S A).val = AuxiliaryCompletion.o C S A := rfl

@[simp] lemma widen_o : widen h (o C S A) = o C T A := rfl

lemma vac_eq : vac = o C S unitR := CoreState.origin_unit.symm

lemma o_pair : o C S (A ◇ B) = o C S A ⊠ o C S B := CoreState.origin_pair A B

end Dome

abbrev MaskedCompletion (C : PriceSystem ι) (S : Mask (Safe C.mood)) : Deck S → Type 1 :=
  Deck.troupe S (Dome C S)

end OAI.NumberTheory.Transcendence.PeriodBounds
