module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ring
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.WittVector.Identities

/-!
# Finite-length Witt stacks

Natural-number length wrapper around the Paper 4 jet ring. Its opaque
model keeps all the data flat during type checking.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open LatticeModifications

/-- Witt vectors truncated to length l. -/
def Stack (p : ℕ) [Fact p.Prime] (l : ℕ) (R : Type) [CommRing R] : Type :=
  JetRing p l R

namespace Stack

variable (p : ℕ) [Fact p.Prime] (l : ℕ) {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

instance : CommRing (Stack p l R) := inferInstanceAs (CommRing (JetRing p l R))

def of : WittVector p R →+* Stack p l R := JetRing.of

lemma surj : Function.Surjective (of p l (R := R)) := JetRing.of_surjective

def map (f : R →+* S) : Stack p l R →+* Stack p l S := JetRing.map f

def teich : R →*₀ Stack p l R :=
  (of p l).toMonoidWithZeroHom.comp
    { WittVector.teichmuller p with map_zero' := WittVector.teichmuller_zero p }

variable {p l} {k : ℕ}

def trunc (h : k ≤ l) : Stack p l R →+* Stack p k R :=
  JetRing.lower (Nat.cast_le.mpr h)

def coeff (x : Stack p l R) (i : Fin l) : R :=
  JetRing.coeff x i (Nat.cast_lt.mpr i.isLt)

@[ext]
lemma ext {x y : Stack p l R} (h : ∀ i, x.coeff i = y.coeff i) : x = y :=
  JetRing.ext fun i hi => h ⟨i,Nat.cast_lt.mp hi⟩

def mk (p : ℕ) [Fact p.Prime] (x : Fin l → R) : Stack p l R :=
  JetRing.mk p fun i hi => x ⟨i,Nat.cast_lt.mp hi⟩

variable (p l)

@[simp]
lemma coeff_mk (x : Fin l → R) (i) : (mk p x).coeff i = x i :=
  JetRing.coeff_mk ..

@[simp]
lemma mk_coeff (x : Stack p l R) : mk p x.coeff = x := ext fun _ => coeff_mk ..

def equiv : Stack p l R ≃ (Fin l → R) :=
  ⟨coeff, mk p, mk_coeff p l, fun x => funext (coeff_mk p l x)⟩

instance [Finite R] : Finite (Stack p l R) :=
  Finite.of_equiv _ (equiv p l).symm

lemma card : Nat.card (Stack p l R) = Nat.card R ^ l := by
  rw [Nat.card_congr (equiv p l),Nat.card_fun,Nat.card_fin]

instance : Subsingleton (Stack p 0 R) := ⟨fun _ _ => ext fun i => Fin.elim0 i⟩

@[simp]
lemma coeff_zero (i) : (0 : Stack p l R).coeff i = 0 := JetRing.coeff_zero ..

@[simp]
lemma coeff_of (x : WittVector p R) (i) :
    (of p l x).coeff i = x.coeff i := JetRing.coeff_of ..

lemma of_eq_iff (x y : WittVector p R) :
    of p l x = of p l y ↔ ∀ i < l, x.coeff i = y.coeff i := by
  simp [Stack.ext_iff, Fin.forall_iff]

@[simp]
lemma map_of (f : R →+* S) (x : WittVector p R) :
    map p l f (of p l x) = of p l (WittVector.map f x) := JetRing.map_of ..

@[simp]
lemma coeff_map (f : R →+* S) (x : Stack p l R) (i) :
    (map p l f x).coeff i = f (x.coeff i) := JetRing.coeff_map ..

lemma map_comp (f : R →+* S) (g : S →+* T) (x : Stack p l R) :
    map p l (g.comp f) x = map p l g (map p l f x) := by ext; simp

@[simp]
lemma map_id (x : Stack p l R) : map p l (RingHom.id R) x = x := by ext; simp

lemma map_injective {f : R →+* S} (h : Function.Injective f) :
    Function.Injective (map p l f) := by
  simp only [Function.Injective,Stack.ext_iff,coeff_map]
  exact fun _ _ he i => h (he i)

lemma map_surjective {f : R →+* S} (h : Function.Surjective f) :
    Function.Surjective (map p l f) := by
  intro x
  choose y hy using fun i => h (x.coeff i)
  exact ⟨mk p y, ext fun i => by rw [coeff_map,coeff_mk,hy]⟩

@[simp]
lemma of_teichmuller (x : R) : of p l (WittVector.teichmuller p x) = teich p l x := rfl

@[simp]
lemma map_teich (f : R →+* S) (x : R) :
    map p l f (teich p l x) = teich p l (f x) := by
  rw [← of_teichmuller,map_of,WittVector.map_teichmuller,of_teichmuller]

lemma coeff_teich (x : R) (i) :
    (teich p l x).coeff i = if i.val = 0 then x else 0 := by
  rw [← of_teichmuller,coeff_of]
  rcases i.val.eq_zero_or_pos with h|h
  · rw [ite_eq_left h,h,WittVector.teichmuller_coeff_zero]
  · rw [ite_eq_right h.ne',WittVector.teichmuller_coeff_pos _ _ _ h]

variable {p l}

@[simp]
lemma trunc_of (h : k ≤ l) (x : WittVector p R) :
    trunc h (of p l x) = of p k x := JetRing.lower_of ..

@[simp]
lemma coeff_trunc (h : k ≤ l) (x : Stack p l R) (i) :
    (trunc h x).coeff i = x.coeff (i.castLE h) := JetRing.coeff_lower ..

lemma trunc_surj (h : k ≤ l) : Function.Surjective (trunc h (p := p) (R := R)) := by
  intro x; obtain ⟨_,rfl⟩ := surj p k x; exact ⟨_,trunc_of h _⟩

@[simp]
lemma trunc_self (x : Stack p l R) : trunc le_rfl x = x := by ext; simp

@[simp]
lemma trunc_trunc {j} (h : j ≤ k) (h' : k ≤ l) (x : Stack p l R) :
    trunc h (trunc h' x) = trunc (h.trans h') x := by ext; simp

lemma trunc_map (h : k ≤ l) (f : R →+* S) (x : Stack p l R) :
    trunc h (map p l f x) = map p k f (trunc h x) := by ext; simp

@[simp]
lemma trunc_teich (p : ℕ) [Fact p.Prime] (h : k ≤ l) (x : R) :
    trunc h (teich p l x) = teich p k x := trunc_of ..

def head (h : 0 < l) : Stack p l R →+* R := JetRing.residue (Nat.cast_pos.mpr h)

lemma head_eq (h : 0 < l) (x : Stack p l R) : head h x = x.coeff ⟨0,h⟩ :=
  JetRing.residue_eq ..

@[simp]
lemma head_teich (p : ℕ) [Fact p.Prime] (h : 0 < l) (x : R) :
    head h (teich p l x) = x := by rw [head_eq, coeff_teich, ite_eq_left rfl]

lemma head_surj (h : 0 < l) : Function.Surjective (head h (p := p) (R := R)) :=
  fun _ => ⟨_,head_teich ..⟩

end Stack
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
end
end

/-!
# Shifting stacks

Verschiebung inclusion and p-power inclusion (char p).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack

variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable {k l : ℕ}

def step (h : k ≤ l) (x : Stack p k R) : Stack p l R :=
  mk p fun i => if h' : l - k ≤ i.val then x.coeff ⟨i-(l-k), by omega⟩ else 0

lemma step_of (h : k ≤ l) (x : WittVector p R) :
    step h (of p k x) = of p l (WittVector.verschiebung^[l-k] x) := by
  ext i
  rw [step, coeff_mk, coeff_of]
  split
  · rw [coeff_of]
    exact ((WittVector.iterate_verschiebung_coeff x (l-k) (i-(l-k))).symm).trans
      (congrArg _ (by omega))
  · exact (WittVector.iterate_verschiebung_coeff_eq_zero x (by omega)).symm

public section

/-- Shift coordinates to the right (iterated Verschiebung). -/
def shift (h : k ≤ l) : Stack p k R →+ Stack p l R where
  toFun := step h
  map_zero' := by ext; simp [step]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := surj p k a
    obtain ⟨y,rfl⟩ := surj p k b
    rw [← map_add,step_of,step_of,step_of,iterate_map_add,map_add]

lemma shift_of (h : k ≤ l) (x : WittVector p R) :
    shift h (of p k x) = of p l (WittVector.verschiebung^[l-k] x) := step_of h x

lemma coeff_shift (h : k ≤ l) (x : Stack p k R) (i) :
    (shift h x).coeff i =
      if h' : l-k ≤ i.val then x.coeff ⟨i-(l-k),by omega⟩ else 0 := by
  change (step h x).coeff i = _
  rw [step,coeff_mk]

lemma shift_injective (h : k ≤ l) : Function.Injective (shift h (p := p) (R := R)) := by
  intro x y he
  ext i
  let j : Fin l := ⟨i+(l-k), by omega⟩
  simpa [j,coeff_shift] using congrArg (·.coeff j) he

lemma mem_range_shift (h : k ≤ l) (x : Stack p l R) :
    x ∈ Set.range (shift h) ↔ trunc (Nat.sub_le l k) x = 0 := by
  rw [Stack.ext_iff]
  constructor
  · rintro ⟨y,rfl⟩ i
    rw [coeff_trunc,coeff_zero,coeff_shift]
    exact dite_eq_right (not_le.mpr i.isLt)
  · intro hx
    refine ⟨mk p fun i => x.coeff ⟨i+(l-k), by omega⟩, ?_⟩
    ext i
    rw [coeff_shift]
    split
    · rw [coeff_mk]
      exact congrArg _ (Fin.ext (by dsimp; omega))
    · have e := hx ⟨i,by omega⟩
      rw [coeff_trunc,coeff_zero] at e
      exact e.symm

lemma map_shift (h : k ≤ l) (f : R →+* S) (x : Stack p k R) :
    map p l f (shift h x) = shift h (map p k f x) := by
  ext i
  rw [coeff_map,coeff_shift,coeff_shift]
  split
  · rw [coeff_map]
  · rw [map_zero]

@[simp]
lemma shift_self (x : Stack p k R) : shift le_rfl x = x := by ext; simp [coeff_shift]

lemma shift_shift {m} (h : k ≤ l) (h' : l ≤ m) (x : Stack p k R) :
    shift h' (shift h x) = shift (h.trans h') x := by
  obtain ⟨_,rfl⟩ := surj p k x
  rw [shift_of,shift_of,shift_of,← Function.iterate_add_apply]
  simp [show m-l+(l-k) = m-k by omega]

variable [CharP R p]

lemma of_iterate_frob (d : ℕ) (y : WittVector p R) :
    of p l (WittVector.frobenius^[d] y) =
      map p l (iterateFrobenius R p d) (of p l y) := by
  ext
  rw [coeff_of,coeff_map,coeff_of,WittVector.iterate_frobenius_coeff,iterateFrobenius_def]

lemma shift_mul (h : k ≤ l) (x : Stack p k R) (y : Stack p l R) :
    shift h x * y = shift h (x * map p k (iterateFrobenius R p (l-k)) (trunc h y)) := by
  obtain ⟨x,rfl⟩ := surj p k x
  obtain ⟨y,rfl⟩ := surj p l y
  rw [shift_of,← map_mul,WittVector.iterate_verschiebung_mul_left,trunc_of,
    ← of_iterate_frob,← map_mul,shift_of]

/-- p-power lift. -/
@[expose] def thicken (h : k ≤ l) : Stack p k R →+ Stack p l R :=
  (shift h).comp (map p k (iterateFrobenius R p (l-k))).toAddMonoidHom

lemma thicken_trunc (h : k ≤ l) (x : Stack p l R) :
    thicken h (trunc h x) = x * p^(l-k) := by
  obtain ⟨x,rfl⟩ := surj p l x
  change shift h (map _ _ _ _) = _
  rw [trunc_of,← of_iterate_frob,shift_of,WittVector.iterate_verschiebung_iterate_frobenius,
    map_mul,map_pow,map_natCast]

lemma p_pow_zero : (p : Stack p l R)^l = 0 := by
  simpa [Subsingleton.elim (1 : Stack p 0 R) 0] using
    (thicken_trunc (Nat.zero_le l) (1 : Stack p l R)).symm


instance : CharP (Stack p l R) (p^l) := by
  have hd : ringChar (Stack p l R) ∣ p^l := ringChar.dvd (by push_cast; exact p_pow_zero)
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Fact.out).mp hd
  by_cases h : i < l
  · exfalso
    have hp : (p : Stack p l R)^i = 0 := by
      rw [← Nat.cast_pow,← he,ringChar.spec]
    have hx := thicken_trunc (Nat.sub_le l i) (1 : Stack p l R)
    rw [map_one,one_mul,show l-(l-i)=i by omega,hp] at hx
    change shift (Nat.sub_le l i) (map _ _ _ _) = 0 at hx
    rw [map_one,← map_zero (shift (Nat.sub_le l i))] at hx
    have hz := congrArg (head (by omega : 0 < l-i)) (shift_injective (Nat.sub_le l i) hx)
    rw [map_one,map_zero, ← Nat.cast_one, CharP.cast_eq_zero_iff R p] at hz
    exact (Nat.Prime.ne_one Fact.out) (Nat.eq_one_of_dvd_one hz)
  · rw [show i = l by omega] at he
    rw [← he]
    exact ringChar.charP _

end
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack
