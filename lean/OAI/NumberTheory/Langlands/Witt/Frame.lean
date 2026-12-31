module

public import OAI.NumberTheory.Langlands.Witt.Bracket

/-!
# Ring of frames

The completion of rational integral Witt vectors for the bracket ideals;
the ring `𝓡` of Paper 4. We use an opaque implementation
of the inverse limit.
-/

noncomputable section
universe u
namespace OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

local notation "L" => Laurent p (unitBall R)
local notation "J" => Laurent.bracket p R

variable (p R) in
/-- Inverse limit data. -/
public structure FrameModel where
  Carrier : Type u
  [ring : CommRing Carrier]
  incl : L →+* Carrier
  eval (s : ℝ) : Carrier →+* L ⧸ J s
  eval_incl (s x) : eval s (incl x) = Ideal.Quotient.mk _ x
  factor (x) {s t} (h : s ≤ t) :
    Ideal.Quotient.factor (Laurent.bracket_anti h) (eval t x) = eval s x
  ext_eval {x y} : (∀ s, eval s x = eval s y) → x = y
  lift (x : (s : ℝ) → L ⧸ J s)
    (hx : ∀ {s t} (h : s ≤ t),
      Ideal.Quotient.factor (Laurent.bracket_anti h) (x t) = x s) :
    ∃ y, ∀ s, eval s y = x s

private def limitSubring : Subring ((s : ℝ) → L ⧸ J s) where
  carrier := {x | ∀ {s t} (h : s ≤ t),
    Ideal.Quotient.factor (Laurent.bracket_anti h) (x t) = x s}
  zero_mem' := fun _ => map_zero _
  one_mem' := fun _ => map_one _

  add_mem' hx hy := fun h => by rw [Pi.add_apply, map_add, hx h, hy h]; rfl
  neg_mem' hx := fun h => by rw [Pi.neg_apply, map_neg, hx h]; rfl
  mul_mem' hx hy := fun h => by rw [Pi.mul_apply, map_mul, hx h, hy h]; rfl

variable (p R) in
public opaque frameModel : FrameModel p R := {
  Carrier := limitSubring (p := p) (R := R)
  incl := (RingHom.pi (fun s => Ideal.Quotient.mk (J s))).codRestrict _
    (fun _ {_ _} _ => Ideal.Quotient.factor_mk _ _)
  eval s := (Pi.evalRingHom _ s).comp limitSubring.subtype
  eval_incl _ _ := rfl
  factor x _ _ h := x.2 h
  ext_eval h := Subtype.ext (funext h)
  lift x hx := ⟨⟨x,hx⟩, fun _ => rfl⟩
}

@[expose] public section

variable (p R) in
/-- Completion of Laurent Witt vectors of the unit ball at the bracket ideals. -/
def Frame := (frameModel p R).Carrier

namespace Frame

instance : CommRing (Frame p R) := (frameModel p R).ring
instance : Algebra L (Frame p R) := RingHom.toAlgebra (frameModel p R).incl


/-- Inclusion of rational Witt vectors. -/
abbrev of : L →+* Frame p R := algebraMap _ _

/-- Projection to depth s. -/
def eval (s : ℝ) : Frame p R →+* L ⧸ J s := (frameModel p R).eval s

variable {s t : ℝ} {x y : Frame p R}

@[simp] lemma eval_of (s : ℝ) (a : L) :
    eval s (of a) = Ideal.Quotient.mk _ a :=
  (frameModel p R).eval_incl s a

@[simp] lemma factor_eval (h : s ≤ t) (x : Frame p R) :
    Ideal.Quotient.factor (Laurent.bracket_anti h) (eval t x) = eval s x :=
  (frameModel p R).factor x h

lemma ext_eval (h : ∀ s, eval s x = eval s y) : x = y :=
  (frameModel p R).ext_eval h

lemma exists_eval (a : (s : ℝ) → L ⧸ J s)
    (ha : ∀ {s t} (h : s ≤ t),
      Ideal.Quotient.factor (Laurent.bracket_anti h) (a t) = a s) :
    ∃ x, ∀ s, eval s x = a s :=
  (frameModel p R).lift a ha

variable (p R) in
/-- Bracket ideal of the completion. -/
def ideal (s : ℝ) : Ideal (Frame p R) := RingHom.ker (eval s)

lemma mem_ideal : x ∈ ideal p R s ↔ eval s x = 0 := Iff.rfl

lemma sub_mem_ideal : x - y ∈ ideal p R s ↔ eval s x = eval s y := by
  rw [mem_ideal, map_sub, sub_eq_zero]

lemma ideal_anti (h : s ≤ t) : ideal p R t ≤ ideal p R s := by
  intro x hx
  rw [mem_ideal, ← factor_eval h, mem_ideal.mp hx, map_zero]

@[simp] lemma of_mem_ideal {a : L} : of a ∈ ideal p R s ↔ a ∈ J s := by
  rw [mem_ideal, eval_of, Ideal.Quotient.eq_zero_iff_mem]

lemma approx (x : Frame p R) (s : ℝ) : ∃ a, x - of a ∈ ideal p R s := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eval s x)
  exact ⟨a, by rw [sub_mem_ideal, eval_of, ha]⟩

lemma sep (h : ∀ s, x ∈ ideal p R s) : x = 0 :=
  ext_eval (fun s => by rw [map_zero]; exact h s)

lemma complete (a : ℝ → Frame p R)
    (ha : ∀ {s t}, s ≤ t → a t - a s ∈ ideal p R s) :
    ∃ x, ∀ s, x - a s ∈ ideal p R s := by
  simp_rw [sub_mem_ideal]
  exact exists_eval _ (fun h => by rw [factor_eval h]; exact sub_mem_ideal.mp (ha h))

lemma mul_mem_ideal (hx : x ∈ ideal p R s) (hy : y ∈ ideal p R t) :
    x * y ∈ ideal p R (s+t) := by
  let d := max (max s t) (s+t)
  obtain ⟨a,ha⟩ := approx x d
  obtain ⟨b,hb⟩ := approx y d
  have hs : s ≤ d := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht : t ≤ d := le_trans (le_max_right _ _) (le_max_left _ _)
  have hd : s+t ≤ d := le_max_right _ _
  have ha' : a ∈ J s := by
    rw [← of_mem_ideal, mem_ideal, ← sub_mem_ideal.mp (ideal_anti hs ha)]
    exact hx
  have hb' : b ∈ J t := by
    rw [← of_mem_ideal, mem_ideal, ← sub_mem_ideal.mp (ideal_anti ht hb)]
    exact hy
  rw [mem_ideal, map_mul, sub_mem_ideal.mp (ideal_anti hd ha),
    sub_mem_ideal.mp (ideal_anti hd hb), ← map_mul, ← map_mul,
    ← mem_ideal, of_mem_ideal]
  exact Laurent.mul_mem_bracket ha' hb'

lemma of_injective : Function.Injective (of : L →+* Frame p R) := by
  intro x y h
  rw [← sub_eq_zero]
  apply Laurent.bracket_sep
  intro s
  rw [← of_mem_ideal, map_sub, h, sub_self]
  exact Ideal.zero_mem _

instance : Nontrivial (Frame p R) := of_injective.nontrivial

local notation "A" => WittVector p (unitBall R)

instance : Algebra A (Frame p R) :=
  (of.comp Laurent.of).toAlgebra

instance : IsScalarTower A L (Frame p R) :=
  .of_algebraMap_eq' rfl

lemma algebraMap_eq (x : A) :
    algebraMap A (Frame p R) x = of (Laurent.of x) := rfl

lemma algebraMap_injective : Function.Injective (algebraMap A (Frame p R)) :=
  of_injective.comp Laurent.of_injective

@[simp] lemma algebraMap_mem_ideal {a : A} :
    algebraMap A (Frame p R) a ∈ ideal p R s ↔ a ∈ bracket p R s := by
  rw [algebraMap_eq, of_mem_ideal, of_mem_bracket]

lemma comap_ideal (s : ℝ) :
    (ideal p R s).comap (algebraMap A (Frame p R)) = bracket p R s :=
  Ideal.ext fun _ => algebraMap_mem_ideal

instance : Algebra ℚ_[p] (Frame p R) :=
  (of.comp (algebraMap ℚ_[p] L)).toAlgebra

instance : IsScalarTower ℚ_[p] L (Frame p R) :=
  .of_algebraMap_eq' rfl

end Frame
end
end OAI.NumberTheory.Langlands.Witt
