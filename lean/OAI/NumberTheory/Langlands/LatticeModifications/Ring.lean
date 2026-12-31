module

public import Mathlib.Data.ENat.Basic
public import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Truncated

/-!
# Truncated Witt rings

We allow finite or infinite precision. We give an interface uniform in this parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable (p : ℕ) [Fact p.Prime] (l : ℕ∞) (R : Type) [CommRing R]

/-- Specification of `JetRing`. -/
structure JetModel where
  Carrier : Type
  [ring : CommRing Carrier]
  trunc : WittVector p R →+* Carrier
  surj : Function.Surjective trunc
  eq_iff (x y) : trunc x = trunc y ↔ ∀ i : ℕ, i < l → x.coeff i = y.coeff i

/-- Implementation, kept opaque for speed. -/
opaque jetModel : JetModel p l R := by
  cases l with
  | top =>
    exact {
      Carrier := WittVector p R
      trunc := RingHom.id _
      surj := Function.surjective_id
      eq_iff := fun x y => ⟨fun (h : x = y) => by simp [h], fun h =>
        WittVector.ext (fun i => h i (by simp))⟩
    }
  | coe n =>
    exact {
      Carrier := TruncatedWittVector p n R
      trunc := WittVector.truncate n
      surj := WittVector.truncate_surjective p n R
      eq_iff x y := by
        constructor
        · intro h i hi
          exact congrArg (fun w => w.coeff (⟨i, by simpa using hi⟩ : Fin n)) h
        · intro h
          exact TruncatedWittVector.ext (fun i => h i (by simp))
    }

/-- Witt vectors truncated to length `l`, allowing `l = ∞`. -/
def JetRing : Type := (jetModel p l R).Carrier

namespace JetRing

instance : CommRing (JetRing p l R) := (jetModel p l R).ring

instance : Algebra (WittVector p R) (JetRing p l R) :=
  let f : WittVector p R →+* JetRing p l R := (jetModel p l R).trunc
  f.toAlgebra

variable {p l R} {m n : ℕ∞} {S T : Type} [CommRing S] [CommRing T]

/-- Truncation. -/
abbrev of : WittVector p R →+* JetRing p l R :=
  algebraMap _ _

lemma of_surjective : Function.Surjective (of : WittVector p R →+* JetRing p l R) :=
  (jetModel p l R).surj

lemma of_eq_iff (x y : WittVector p R) :
    of (l := l) x = of y ↔ ∀ i : ℕ, i < l → x.coeff i = y.coeff i :=
  (jetModel p l R).eq_iff ..

/-- A Witt coefficient. -/
def coeff (x : JetRing p l R) (i : ℕ) (_ : i < l) : R :=
  (of_surjective x).choose.coeff i

@[simp]
lemma coeff_of (x : WittVector p R) (i : ℕ) (hi : i < l) :
    (of x).coeff i hi = x.coeff i :=
  (of_eq_iff ..).mp (of_surjective _).choose_spec i hi

@[ext]
lemma ext {x y : JetRing p l R} (h : ∀ i hi, x.coeff i hi = y.coeff i hi) : x = y := by
  obtain ⟨x, rfl⟩ := of_surjective x
  obtain ⟨y, rfl⟩ := of_surjective y
  simpa only [of_eq_iff, coeff_of] using h

/-- Specify Witt coefficients. -/
def mk (p : ℕ) [Fact p.Prime] (f : ∀ i : ℕ, i < l → R) : JetRing p l R :=
  of (WittVector.mk p (fun i => if hi : i < l then f i hi else 0))

@[simp] lemma coeff_mk (f : ∀ i : ℕ, i < l → R) (i : ℕ) (hi : i < l) :
    (mk p f).coeff i hi = f i hi := by
  simp [mk, hi]

@[simp] lemma coeff_zero (i : ℕ) (hi : i < l) : (0 : JetRing p l R).coeff i hi = 0 := by
  rw [← map_zero of]
  simp only [coeff_of, WittVector.zero_coeff]

instance : Subsingleton (JetRing p 0 R) := ⟨fun _ _ => ext (by simp)⟩


/-- Lower the precision. -/
def lower (h : l ≤ m) : JetRing p m R →+* JetRing p l R :=
  of.liftOfSurjective of_surjective ⟨of, by
    intro x hx
    rw [RingHom.mem_ker, ← map_zero of, of_eq_iff] at hx ⊢
    exact fun i hi => hx i (hi.trans_le h)⟩

@[simp] lemma lower_of (h : l ≤ m) (x : WittVector p R) :
    lower h (of x) = of x :=
  RingHom.liftOfSurjective_comp_apply ..

@[simp] lemma coeff_lower (h : l ≤ m) (x : JetRing p m R) (i : ℕ) (hi : i < l) :
    (lower h x).coeff i hi = x.coeff i (hi.trans_le h) := by
  obtain ⟨x, rfl⟩ := of_surjective x
  simp

@[simp] lemma lower_refl (x : JetRing p l R) : lower le_rfl x = x :=
  ext fun _ _ => coeff_lower ..

lemma lower_lower (h : l ≤ m) (k : m ≤ n) (x : JetRing p n R) :
    lower h (lower k x) = lower (h.trans k) x :=
  ext (by simp)

/-- Map of coefficients. -/
def map (f : R →+* S) : JetRing p l R →+* JetRing p l S :=
  of.liftOfSurjective of_surjective ⟨of.comp (WittVector.map f), by
    intro x hx
    rw [RingHom.mem_ker, ← map_zero of, of_eq_iff] at hx
    rw [RingHom.mem_ker, ← map_zero (of.comp (WittVector.map f)), RingHom.comp_apply,
      RingHom.comp_apply,
      of_eq_iff]
    intro i hi; simp only [WittVector.map_coeff, hx i hi]⟩

@[simp] lemma map_of (f : R →+* S) (x : WittVector p R) :
    map f (of (l := l) x) = of (WittVector.map f x) :=
  RingHom.liftOfSurjective_comp_apply ..

@[simp] lemma coeff_map (f : R →+* S) (x : JetRing p l R) (i : ℕ) (hi : i < l) :
    (map f x).coeff i hi = f (x.coeff i hi) := by
  obtain ⟨x, rfl⟩ := of_surjective x
  simp

lemma map_id : map (RingHom.id R) = RingHom.id (JetRing p l R) :=
  RingHom.ext fun _ => ext (by simp)

lemma map_comp (f : R →+* S) (g : S →+* T) :
    map (p := p) (l := l) (g.comp f) = (map g).comp (map f) :=
  RingHom.ext fun _ => ext (by simp)

lemma lower_map (h : l ≤ m) (f : R →+* S) (x : JetRing p m R) :
    lower h (map f x) = map f (lower h x) :=
  ext (by simp)

/-- Infinite precision. -/
def topEquiv : WittVector p R ≃+* JetRing p ⊤ R :=
  RingEquiv.ofBijective of
    ⟨fun _ _ h => WittVector.ext fun i => (of_eq_iff ..).mp h i (by simp), of_surjective⟩

lemma topEquiv_apply (x : WittVector p R) : topEquiv x = of x := rfl

/-- The zeroth Witt coefficient. -/
def residue (h : 0 < l) : JetRing p l R →+* R :=
  of.liftOfSurjective of_surjective ⟨WittVector.constantCoeff, by
    intro x hx
    rw [RingHom.mem_ker, ← map_zero of, of_eq_iff] at hx
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply]
    simpa using hx 0 (by simpa using h)⟩

lemma residue_of (h : 0 < l) (x : WittVector p R) :
    residue h (of x) = x.coeff 0 :=
  RingHom.liftOfSurjective_comp_apply ..

lemma residue_eq (h : 0 < l) (x : JetRing p l R) :
    residue h x = x.coeff 0 (by simpa using h) := by
  obtain ⟨x, rfl⟩ := of_surjective x
  rw [residue_of, coeff_of]

/-- Set-theoretic section by padding zeros. -/
def out (x : JetRing p l R) : WittVector p R :=
  WittVector.mk p fun i => if h : i < l then x.coeff i h else 0

lemma out_coeff (x : JetRing p l R) (i : ℕ) :
    x.out.coeff i = if h : i < l then x.coeff i h else 0 := rfl

@[simp] lemma of_out (x : JetRing p l R) : of x.out = x :=
  ext fun _ hi => by simp [out_coeff, hi]

lemma out_map (f : R →+* S) (x : JetRing p l R) :
    (map f x).out = WittVector.map f x.out := by
  ext i
  by_cases hi : i < l <;> simp [out_coeff, hi]

end OAI.NumberTheory.Langlands.LatticeModifications.JetRing
