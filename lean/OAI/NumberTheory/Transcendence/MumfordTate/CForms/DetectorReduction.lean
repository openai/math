module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorEcho
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorPulse
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The finite-level cubes

Reduction of the integral subrings of a `Box` modulo powers of p.
Derivations, residues with values in ZMod, and a Frobenius lift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory

variable {n : ℕ}

namespace Box

variable (B : Box n) (p : Nat.Primes)
variable {a b c : Vertex n}

def Oface (f : a ⟶ b) : B.O p a →+* B.O p b :=
  ((B.face f).comp (B.O p a).subtype).codRestrict _ (fun x => B.face_mem p f x.prop)

@[simp] lemma coe_Oface (f : a ⟶ b) (x : B.O p a) :
    (B.Oface p f x : B.R b) = B.face f x := rfl

def OD (i : Dir n) : B.O p a →+ B.O p a where
  toFun x := ⟨B.D i x, B.D_mem p _ x.prop⟩
  map_zero' := Subtype.ext (map_zero (B.D _))
  map_add' _ _ := Subtype.ext (map_add (B.D _) ..)

@[simp] lemma coe_OD (i : Dir n) (x : B.O p a) :
    (B.OD p i x : B.R a) = B.D i x := rfl

lemma OD_mul (i : Dir n) (x y : B.O p a) :
    B.OD p i (x*y) = x * B.OD p i y + y * B.OD p i x :=
  Subtype.ext ((B.D i).leibniz ..)

set_option backward.isDefEq.respectTransparency false in
def Ores (j : ℕ) : B.O p a →+ ℤ_[p] where
  toFun x := ⟨B.res j (x : B.R a), by
    rw [Padic.eq_padicNorm]
    exact_mod_cast B.res_mem p _ x.prop⟩
  map_zero' := by apply PadicInt.ext; simp
  map_add' _ _ := by apply PadicInt.ext; simp

@[simp] lemma coe_Ores (j : ℕ) (x : B.O p a) :
    (B.Ores p j x : ℚ_[p]) = B.res j (x : B.R a) := rfl

def Ophi : B.O p a →+* B.O p a :=
  ((B.phi p).comp (B.O p a).subtype).codRestrict _ (fun x => by
    obtain ⟨y,hy,e⟩ := B.phi_mod p x.prop
    change B.phi p (x : B.R a) ∈ _
    rw [e]
    exact add_mem (pow_mem x.prop _) (mul_mem (natCast_mem _ _) hy))

@[simp] lemma coe_Ophi (x : B.O p a) :
    (B.Ophi p x : B.R a) = B.phi p x := rfl

variable (s : ℕ)

/-- The ring at a vertex, modulo p^s. -/
abbrev Q (a : Vertex n) : Type :=
  B.O p a ⧸ Ideal.span {((p.val^s : ℕ) : B.O p a)}

def red : B.O p a →+* B.Q p s a := Ideal.Quotient.mk _

lemma red_surj : Function.Surjective (B.red p s (a := a)) :=
  Ideal.Quotient.mk_surjective

lemma Q_rel (a) : ((p.val^s : ℕ) : B.Q p s a) = 0 := by
  rw [← map_natCast (B.red p s)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def descendAdd {T : Type*} [CommRing T] (rel : ((p.val^s : ℕ) : T) = 0)
    (f : B.O p a →+ T) : B.Q p s a →+ T :=
  QuotientAddGroup.lift (Ideal.span {((p.val^s : ℕ) : B.O p a)}).toAddSubgroup f (by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    change f _ = 0
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, rel, zero_mul])

def descend {T : Type*} [CommRing T] (rel : ((p.val^s : ℕ) : T) = 0)
    (f : B.O p a →+* T) : B.Q p s a →+* T :=
  Ideal.Quotient.lift _ f (by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, rel, zero_mul])

def Qface (f : a ⟶ b) : B.Q p s a →+* B.Q p s b :=
  B.descend p s (B.Q_rel ..) ((B.red p s).comp (B.Oface p f))

def Qphi : B.Q p s a →+* B.Q p s a :=
  B.descend p s (B.Q_rel ..) ((B.red p s).comp (B.Ophi p))

def QD (i : Dir n) : B.Q p s a →+ B.Q p s a :=
  B.descendAdd p s (B.Q_rel ..) ((B.red p s).toAddMonoidHom.comp (B.OD p i))

def Qres (j : ℕ) : B.Q p s a →+ ZMod (p.val^s) :=
  B.descendAdd p s (ZMod.natCast_self _)
    ((PadicInt.toZModPow s).toAddMonoidHom.comp (B.Ores p j))

@[simp] lemma Qface_red (f : a ⟶ b) (x) :
    B.Qface p s f (B.red p s x) = B.red p s (B.Oface p f x) := rfl

@[simp] lemma Qphi_red (x : B.O p a) :
    B.Qphi p s (B.red p s x) = B.red p s (B.Ophi p x) := rfl

@[simp] lemma QD_red (i : Dir n) (x : B.O p a) :
    B.QD p s i (B.red p s x) = B.red p s (B.OD p i x) := rfl

@[simp] lemma Qres_red (j : ℕ) (x : B.O p a) :
    B.Qres p s j (B.red p s x) = PadicInt.toZModPow s (B.Ores p j x) := rfl

lemma Qface_id (x : B.Q p s a) : B.Qface p s (𝟙 a) x = x := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  rw [Qface_red]
  exact congrArg _ (Subtype.ext (B.face_id _))

lemma Qface_comp (f : a ⟶ b) (g : b ⟶ c) (x) :
    B.Qface p s (f ≫ g) x = B.Qface p s g (B.Qface p s f x) := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  simp only [Qface_red]
  exact congrArg _ (Subtype.ext (B.face_comp f g _))

lemma Qphi_face (f : a ⟶ b) (x) :
    B.Qphi p s (B.Qface p s f x) = B.Qface p s f (B.Qphi p s x) := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  simp only [Qface_red, Qphi_red]
  exact congrArg _ (Subtype.ext (B.phi_face p f _))

lemma Qphi_mod (x : B.Q p s a) : ∃ y, B.Qphi p s x = x^p.val + p.val * y := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  obtain ⟨y,hy,h⟩ := B.phi_mod p x.prop
  have h' : B.Ophi p x = x^p.val + p.val * (⟨y,hy⟩ : B.O p a) := Subtype.ext (by simpa)
  exact ⟨B.red p s ⟨y,hy⟩, by rw [Qphi_red, h', map_add, map_pow, map_mul, map_natCast]⟩

lemma QD_mul (i : Dir n) (x y : B.Q p s a) :
    B.QD p s i (x*y) = x * B.QD p s i y + y * B.QD p s i x := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  obtain ⟨y,rfl⟩ := B.red_surj p s y
  rw [← map_mul]
  simp_rw [QD_red, OD_mul, map_add, map_mul]

lemma QD_comm (i k : Dir n) (x : B.Q p s a) :
    B.QD p s i (B.QD p s k x) = B.QD p s k (B.QD p s i x) := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  simp only [QD_red]
  exact congrArg _ (Subtype.ext (B.commute i k _))

lemma QD_torus (i : Fin n) (f : a ⟶ b) (x) :
    B.QD p s (some i) (B.Qface p s f x) =
      B.Qface p s f (B.QD p s (some i) x) := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  simp only [QD_red, Qface_red]
  exact congrArg _ (Subtype.ext (B.D_face f _ i))

lemma QD_low (i : Fin n) (x) :
    B.QD p s none (B.Qface p s (a.low i) x) =
      B.Qface p s (a.low i) (B.QD p s none x) := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  simp only [QD_red, Qface_red]
  exact congrArg _ (Subtype.ext (by simp [B.D_face_base, Vertex.low]))

lemma QD_high {i} (hi : i ∈ a.rem) (x) :
    B.QD p s none (B.Qface p s (Vertex.high hi) x) =
      B.Qface p s (Vertex.high hi) (B.QD p s none x + B.QD p s (some i) x) := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  rw [Qface_red, QD_red, QD_red, QD_red, ← map_add, Qface_red]
  exact congrArg _ (Subtype.ext (by simp [B.D_face_base, Vertex.high]))

lemma Qres_face (f : a ⟶ b) (j : ℕ) (x) :
    B.Qres p s j (B.Qface p s f x) = B.Qres p s j x := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  rw [Qface_red, Qres_red, Qres_red]
  exact congrArg _ (PadicInt.ext (by simp [res_face]))

lemma Qres_torus (j : ℕ) (i : Fin n) (x : B.Q p s a) :
    B.Qres p s j (B.QD p s (some i) x) = 0 := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  rw [QD_red, Qres_red, ← map_zero (PadicInt.toZModPow _)]
  exact congrArg _ (PadicInt.ext (by simp [res_torus]))

lemma Qres_base (j : ℕ) (x : B.Q p s a) :
    B.Qres p s j (B.QD p s none x) = j * B.Qres p s j x := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  rw [QD_red, Qres_red, Qres_red, ← map_natCast (PadicInt.toZModPow s) j, ← map_mul]
  exact congrArg _ (PadicInt.ext (by simp [res_base]))

lemma Qres_phi (j : ℕ) (x : B.Q p s a) :
    B.Qres p s (p*j) (B.Qphi p s x) = B.Qres p s j x := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  rw [Qphi_red, Qres_red, Qres_red]
  exact congrArg _ (PadicInt.ext (by simp [res_phi]))

lemma QD_phi (i : Dir n) (x : B.Q p s a) :
    B.QD p s i (B.Qphi p s x) = p.val * B.Qphi p s (B.QD p s i x) := by
  obtain ⟨x,rfl⟩ := B.red_surj p s x
  simp only [Qphi_red, QD_red]
  rw [← map_natCast (B.red p s), ← map_mul]
  exact congrArg _ (Subtype.ext (by simp [D_phi]))

lemma QD_phi_iterate (k : ℕ) (i : Dir n) (x : B.Q p s a) :
    B.QD p s i ((B.Qphi p s)^[k] x) =
      p.val^k * (B.Qphi p s)^[k] (B.QD p s i x) := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [Function.iterate_succ_apply', QD_phi, h, map_mul, map_pow, map_natCast,
      Function.iterate_succ_apply', ← mul_assoc, ← pow_succ']

lemma Qres_phi_iterate (j k : ℕ) (x : B.Q p s a) :
    B.Qres p s (p.val^k*j) ((B.Qphi p s)^[k] x) = B.Qres p s j x := by
  induction k with
  | zero => simp
  | succ k h => rw [Function.iterate_succ_apply', pow_succ', mul_assoc, Qres_phi, h]

end Box

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
