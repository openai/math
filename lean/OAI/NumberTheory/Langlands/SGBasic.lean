module

public import OAI.NumberTheory.Langlands.SG
public import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Basic categorical calculus for symmetric monoidal groupoids
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped SG

variable {G H I : SG} {X X' Y Y' Z : G}

theorem GA.postcomp {f g : GA X Y} (p : f = g) {Z : G} (h : GA Y Z) :
    f ≫₉ h = g ≫₉ h :=
  congrArg (· ≫₉ h) p

namespace SG

/-- E.g. `rw [ra₉% e]`: if `e : ∀ ..., f ≫₉ g = h`,
conclusion becomes `∀ {_} k, f ≫₉ g ≫₉ k = h ≫₉ k`.
Removes identities. -/
scoped elab "ra₉% " e:term : term =>
  elabReassoc ``GA.postcomp [``GA.id_seq, ``GA.seq_id, ``GA.seq_assoc] e

end SG

namespace GA

@[simp]
theorem cancel_left (f : GA X Y) {g h : GA Y Z} : f ≫₉ g = f ≫₉ h ↔ g = h := by
  constructor
  · intro e
    simpa using congrArg (f.inv ≫₉ ·) e
  · rintro rfl; rfl

@[simp]
theorem cancel_right (f : GA Y Z) {g h : GA X Y} : g ≫₉ f = h ≫₉ f ↔ g = h := by
  constructor
  · intro e
    simpa using congrArg (· ≫₉ f.inv) e
  · rintro rfl; rfl

@[simp]
theorem inv_inv (f : GA X Y) : f.inv.inv = f := by
  apply (cancel_left f.inv).mp
  rw [seq_inv, inv_seq]

theorem inv_seq_eq {f : GA Y X} {g : GA Y Z} {h : GA X Z} :
    f.inv ≫₉ g = h ↔ g = f ≫₉ h := by
  rw [← cancel_left f, seq_inv_assoc]

theorem seq_inv_eq {f : GA X Y} {g : GA Z Y} {h : GA X Z} :
    f ≫₉ g.inv = h ↔ f = h ≫₉ g := by
  rw [← cancel_right g, seq_assoc, inv_seq, seq_id]

theorem inv_eq_of_seq_eq {f : GA X Y} {g : GA Y X} (h : f ≫₉ g = id _) : f.inv = g := by
  rw [← cancel_left f, seq_inv, h]

@[simp]
theorem inv_id (X : G) : (id X).inv = id X :=
  inv_eq_of_seq_eq (id_seq _)

theorem seq_inv_rev (f : GA X Y) (g : GA Y Z) :
    (f ≫₉ g).inv = g.inv ≫₉ f.inv :=
  inv_eq_of_seq_eq (by simp)

theorem inv_tensor (f : GA X X') (g : GA Y Y') :
    (f ⊗₉ g).inv = f.inv ⊗₉ g.inv :=
  inv_eq_of_seq_eq (by simp [← tensor_seq])

@[simp]
theorem inv_braid (X Y : G) : (braid X Y).inv = braid Y X :=
  inv_eq_of_seq_eq (symmetry ..)

@[simp]
theorem symmetry_assoc (X Y : G) (f : GA (X ⋄₉ Y) Z) :
    braid X Y ≫₉ braid Y X ≫₉ f = f := by
  rw [← seq_assoc, symmetry, id_seq]

theorem id_tensor_seq (W : G) (f : GA X Y) (g : GA Y Z) :
    id W ⊗₉ (f ≫₉ g) = id W ⊗₉ f ≫₉ id W ⊗₉ g := by rw [← tensor_seq, id_seq]

theorem seq_tensor_id (f : GA X Y) (g : GA Y Z) (W : G) :
    (f ≫₉ g) ⊗₉ id W = f ⊗₉ id W ≫₉ g ⊗₉ id W := by rw [← tensor_seq, id_seq]

end GA

namespace SGFun

@[instance_reducible] def id (G : SG) : SGFun G G where
  obj X := X
  map f := f
  mul X Y := .id _
  unit := .id _
  map_id _ := rfl
  map_seq _ _ := rfl
  mul_nat _ _ := by simp
  assoc _ _ _ := by simp
  braid _ _ := by simp
  lunit _ := by simp
  runit _ := by simp

variable (F : SGFun G H)

@[simp]
theorem map_inv (f : GA X Y) : F.map f.inv = (F.map f).inv :=
  (GA.inv_eq_of_seq_eq (by rw [← map_seq, GA.seq_inv, map_id])).symm

theorem map_tensor (f : GA X X') (g : GA Y Y') :
    F.map (f ⊗₉ g) = (F.mul _ _).inv ≫₉ F.map f ⊗₉ F.map g ≫₉ F.mul _ _ :=
  (GA.inv_seq_eq.mpr (F.mul_nat f g)).symm

theorem mul_nat_left (f : GA X X') (Y : G) :
    F.map f ⊗₉ GA.id (F Y) ≫₉ F.mul _ _ = F.mul _ _ ≫₉ F.map (f ⊗₉ GA.id Y) := by
  simpa only [map_id] using F.mul_nat f (.id Y)

theorem mul_nat_right (X : G) (f : GA Y Y') :
    GA.id (F X) ⊗₉ F.map f ≫₉ F.mul _ _ = F.mul _ _ ≫₉ F.map (GA.id X ⊗₉ f) := by
  simpa only [map_id] using F.mul_nat (.id X) f

@[instance_reducible]
def seq (F' : SGFun H I) : SGFun G I where
  obj X := F' (F X)
  map f := F'.map (F.map f)
  map_id _ := by simp
  map_seq _ _ := by simp
  mul _ _ := F'.mul _ _ ≫₉ F'.map (F.mul _ _)
  unit := F'.unit ≫₉ F'.map F.unit
  mul_nat _ _ := by
    rw [ra₉% F'.mul_nat]
    rw [GA.seq_assoc, ← F'.map_seq, F.mul_nat, F'.map_seq]
  assoc X Y Z := by
    simp only [GA.seq_tensor_id, GA.id_tensor_seq, GA.seq_assoc]
    rw [ra₉% F'.mul_nat_left, ra₉% F'.mul_nat_right]
    simp only [← F'.map_seq]
    rw [F.assoc, F'.map_seq, ra₉% F'.assoc]
  braid X Y := by
    rw [GA.seq_assoc, ← F'.map_seq, F.braid, F'.map_seq, ra₉% F'.braid]
  lunit X := by
    simp only [GA.seq_tensor_id, GA.seq_assoc]
    rw [ra₉% F'.mul_nat_left]
    simp only [← F'.map_seq]
    rw [F.lunit, F'.lunit]
  runit X := by
    simp only [GA.id_tensor_seq, GA.seq_assoc]
    rw [ra₉% F'.mul_nat_right]
    simp only [← F'.map_seq]
    rw [F.runit, F'.runit]

variable (F' : SGFun H I)

@[simp] theorem seq_obj (X : G) : (F.seq F') X = F' (F X) := rfl
@[simp] theorem seq_map (f : GA X Y) : (F.seq F').map f = F'.map (F.map f) := rfl
@[simp] theorem seq_mul (X Y : G) :
    (F.seq F').mul X Y = F'.mul _ _ ≫₉ F'.map (F.mul X Y) := rfl
@[simp] theorem seq_unit :
    (F.seq F').unit = F'.unit ≫₉ F'.map F.unit := rfl

end SGFun

namespace SGNat

variable {F F' F'' : SGFun G H}

def refl (F : SGFun G H) : SGNat F F where
  app _ := .id _
  natural _ := by simp
  mul _ _ := by simp
  unit := by simp

def trans (e : SGNat F F') (e' : SGNat F' F'') : SGNat F F'' where
  app _ := e.app _ ≫₉ e'.app _
  natural _ := by rw [ra₉% e.natural, e'.natural, GA.seq_assoc]
  mul _ _ := by rw [ra₉% e.mul, e'.mul, GA.tensor_seq, GA.seq_assoc]
  unit := by rw [ra₉% e.unit, e'.unit]

def symm (e : SGNat F F') : SGNat F' F where
  app _ := (e.app _).inv
  natural _ := by rw [GA.seq_inv_eq, GA.seq_assoc, e.natural, GA.inv_seq_assoc]
  mul _ _ := by
    rw [← GA.inv_tensor]
    rw [GA.seq_inv_eq, GA.seq_assoc, e.mul, GA.inv_seq_assoc]
  unit := GA.seq_inv_eq.mpr e.unit.symm

def pre (e : SGNat F F') (L : SGFun I G) : SGNat (L.seq F) (L.seq F') where
  app X := e.app (L X)
  natural f := e.natural (L.map f)
  mul _ _ := by simp only [SGFun.seq_mul, GA.seq_assoc]; rw [e.natural, ra₉% e.mul]
  unit := by rw [SGFun.seq_unit, GA.seq_assoc, e.natural, ra₉% e.unit, SGFun.seq_unit]

def post (e : SGNat F F') (L : SGFun H I) : SGNat (F.seq L) (F'.seq L) where
  app X := L.map (e.app X)
  natural _ := by simp only [SGFun.seq_map, ← L.map_seq]; rw [e.natural]
  mul _ _ := by
    simp only [SGFun.seq_mul, GA.seq_assoc]
    rw [ra₉% L.mul_nat, ← L.map_seq, e.mul, L.map_seq]
  unit := by rw [SGFun.seq_unit, GA.seq_assoc, ← L.map_seq, e.unit, SGFun.seq_unit]

end SGNat

end OAI.NumberTheory.Langlands
