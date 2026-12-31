module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Coset
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Congr
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Agreement of lattices -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coset

variable {n : ℕ} {E E' A R B S : Type}
  [CommRing A] [CommRing R] [Algebra A R]
  [CommRing B] [CommRing S] [Algebra B S]

noncomputable def reduce (I : Ideal R) : Coset n E A R → Coset n E A (R ⧸ I) :=
  map (RingHom.id A) (Ideal.Quotient.mk I) (fun _ => rfl)

lemma reduce_mk (I : Ideal R) (x : Gauge n E R) :
    reduce I (mk A x) = mk A (Gauge.map (Ideal.Quotient.mk I) x) := rfl

/-- Lattices agree through depth `I`, i.e. frames agree up to integral
change of basis. -/
def Close (I : Ideal R) (L M : Coset n E A R) : Prop :=
  reduce I L = reduce I M

variable {I J : Ideal R} {K : Ideal S} {x y : Gauge n E R} {L M N : Coset n E A R}

lemma close_mk :
    Close I (mk A x) (mk A y) ↔
      ∃ a, Gauge.Congr I (x * Gauge.map (algebraMap A R) a) y := by
  rw [Close, reduce_mk, reduce_mk, mk_eq_mk]
  simp only [Gauge.Congr, map_mul]
  rfl

@[simp] lemma close_bot : Close ⊥ L M ↔ L = M := by
  cases L; cases M
  rw [close_mk, mk_eq_mk]
  simp only [Gauge.congr_bot]

lemma close_mk_of_congr (h : Gauge.Congr I x y) :
    Close I (mk A x) (mk A y) :=
  congrArg (mk A) h

namespace Close

@[refl, simp] lemma refl (I : Ideal R) (L : Coset n E A R) : Close I L L := rfl

@[symm] lemma symm (h : Close I L M) : Close I M L := Eq.symm h

@[trans] lemma trans (h : Close I L M) (h' : Close I M N) : Close I L N :=
  Eq.trans h h'

lemma frame (h : Close I (mk A x) M) :
    ∃ y, mk A y = M ∧ Gauge.Congr I x y := by
  cases M
  obtain ⟨a, ha⟩ := close_mk.mp h.symm
  exact ⟨_, mk_mul_map _ _, ha.symm⟩

lemma mono (h : Close I L M) (le : I ≤ J) : Close J L M := by
  cases L
  obtain ⟨y, rfl, hy⟩ := frame h
  exact close_mk_of_congr (hy.mono le)

lemma smul (h : Close I L M) (hg : Gauge.Congr I x y) :
    Close I (x • L) (y • M) := by
  cases L
  obtain ⟨z, rfl, hz⟩ := frame h
  exact close_mk_of_congr (hg.mul hz)

variable (s : E ≃ E') (f : A →+* B) (g : R →+* S)
  (c : ∀ a, g (algebraMap A R a) = algebraMap B S (f a))

lemma shiftMap (h : Close I L M) (le : I ≤ K.comap g) :
    Close K (shiftMap s f g c L) (shiftMap s f g c M) := by
  cases L
  obtain ⟨y, rfl, hy⟩ := frame h
  exact close_mk_of_congr (hy.shiftMap _ _ le)

lemma map (h : Close I L M) (le : I ≤ K.comap g) :
    Close K (map f g c L) (map f g c M) :=
  h.shiftMap _ f g c le

end Close
end OAI.NumberTheory.Langlands.LatticeModifications.Coset
