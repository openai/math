module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Transport
public import OAI.NumberTheory.Langlands.LatticeModifications.Shrink

/-! # Scaling lattices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable (p A) in
lemma isUnit_p : IsUnit (p : Ghost p A) := by
  simpa using (Laurent.isUnit_p (R := A) (p := p)).map
    (algebraMap (Laurent p A) (Ghost p A))

variable (p A) in
/-- Abstract p^i. -/
def power (i : ℤ) : (Ghost p A)ˣ := (isUnit_p p A).unit ^ i

lemma power_add (i j : ℤ) : power p A (i+j) = power p A i * power p A j :=
  zpow_add ..

@[simp] lemma power_zero : power p A 0 = 1 := zpow_zero _

@[simp] lemma power_one : (power p A 1).val = p := by simp [power]

lemma map_power (f : A →+* B) (i : ℤ) :
    Ghost.map f (power p A i).val = (power p B i).val := by
  let F := Units.map (Ghost.map (p := p) f).toMonoidHom
  have h : F (isUnit_p p A).unit = (isUnit_p p B).unit :=
    Units.ext (map_natCast (Ghost.map f) p)
  show (F _).val = _
  rw [power, map_zpow, h]; rfl

/-- Scalar multiplication by p^i. -/
def scale (i : ℤ) : Aut p n A := LinearEquiv.smulOfUnit (power p A i)

lemma scale_apply (i : ℤ) (x : Vec p n A) :
    scale i x = (power p A i).val • x := rfl

@[simp] lemma scale_zero : (scale 0 : Aut p n A) = 1 :=
  LinearEquiv.ext fun x => by rw [scale_apply, power_zero, Units.val_one, one_smul]; rfl

lemma scale_add (i j : ℤ) :
    (scale (i+j) : Aut p n A) = scale i * scale j := by
  refine LinearEquiv.ext fun x => ?_
  rw [scale_apply, power_add, Units.val_mul, mul_smul]
  rfl

lemma scale_neg (i : ℤ) : (scale (-i) : Aut p n A) = (scale i).symm :=
  eq_inv_of_mul_eq_one_left (by rw [← scale_add, neg_add_cancel, scale_zero])

@[simp] lemma scale_one (x : Vec p n A) : scale 1 x = (p : WittVector p A) • x := by
  rw [scale_apply, power_one, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

lemma scale_nat (i : ℕ) (x : Vec p n A) :
    scale i x = (p : WittVector p A) ^ i • x := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, scale_add, pow_succ', mul_smul]
    change scale 1 (scale n x) = _
    rw [ih, scale_one]

@[simp] lemma mapVec_scale (f : A →+* B) (i : ℤ) (x : Vec p n A) :
    mapVec f (scale i x) = scale i (mapVec f x) := by
  funext
  simp [scale_apply, map_power]

variable [ZeroCast A p] [PerfectRing A p] [ZeroCast B p] [PerfectRing B p]

instance : ShrinkAction (Lat p n A) where
  shrinkBy i := transport (scale i)
  shrinkBy_zero _ := by rw [scale_zero, transport_one]
  shrinkBy_add _ _ _ := by rw [scale_add, transport_mul]
  shrinkBy_mono _ := transport_mono _
  shrinkBy_one_le L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_transport ..).mp hx
    rw [scale_one]
    exact L.sub.smul_mem _ hy

lemma shrink_def (i : ℤ) (L : Lat p n A) : shrinkBy i L = transport (scale i) L := rfl

lemma mem_shrink (i : ℤ) (L : Lat p n A) (x : Vec p n A) :
    x ∈ (shrinkBy i L).sub ↔ scale (-i) x ∈ L.sub := by
  rw [scale_neg]
  exact mem_transport_iff ..

lemma shrink_le (i : ℤ) (L M : Lat p n A) :
    shrinkBy i L ≤ M ↔ ∀ x ∈ L.sub, scale i x ∈ M.sub := by
  refine ⟨fun h x hx => h ((mem_transport ..).mpr ⟨x, hx, rfl⟩), ?_⟩
  intro h x hx
  obtain ⟨y, hy, rfl⟩ := (mem_transport ..).mp hx
  exact h y hy

@[simp] lemma map_shrink (f : A →+* B) (i : ℤ) (L : Lat p n A) :
    (shrinkBy i L).map f = shrinkBy i (L.map f) :=
  map_transport _ _ f _ (mapVec_scale f i)

lemma shrinkHom_map (f : A →+* B) : ShrinkHom (map (p := p) (n := n) f) :=
  ⟨map_mono _, map_shrink _⟩

@[simp] lemma transport_shrink (g : Aut p n A) (i : ℤ) (L : Lat p n A) :
    transport g (shrinkBy i L) = shrinkBy i (transport g L) := by
  rw [shrink_def, shrink_def, ← transport_mul, ← transport_mul]
  congr 1
  refine LinearEquiv.ext fun x => ?_
  change g (scale i x) = scale i (g x)
  rw [scale_apply, scale_apply, map_smul]

lemma shrinkHom_transport (g : Aut p n A) : ShrinkHom (transport g) :=
  ⟨transport_mono _, transport_shrink _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lat
