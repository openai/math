module

public import OAI.ArithmeticGeometry.Langlands.Slot
public import OAI.NumberTheory.Langlands.Probe.Funding
public import OAI.NumberTheory.Langlands.Probe.Single

/-!
# An effective unary probe model gives a slot
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open ArithmeticGeometry.Langlands

open CategoryTheory UpperHalfPlane

/-- Put an upper half-plane parameter in the unary axis. -/
def here (z : ℍ) := pt (z : ℂ)

lemma here_mem (z) : here z ∈ upper := fun _ => z.im_pos

lemma right_pt (d) (z : ℍ) (x : ℝ) :
    right (one d) (here z) (pt x) = d * Slot.angle z x := by
  simp [right, one, here, angle, Slot.angle]

lemma left_pt (d) (z : ℍ) (x : ℝ) :
    left (one d) (here z) (pt x) = d * (1 - Slot.angle z x) := by
  simp [left, one, here, angle, Slot.angle]

variable {C A : TriCat.{0}}

/-- Slot from unary probe evaluations and prices. -/
@[instance_reducible]
def slot (Γ : (Unit → ℚ) → C ⥤ A) (P : Price A) (V : ℍ → Price C) :
    Slot.RatSlot where
  Act := C
  Coef := A
  Γ t := Γ (pt t)
  Q := P
  P := V

/-- Rates from a unary gauge. -/
def Gauge.rates (B : Gauge Unit) : Slot.Rates where
  recover z x := B.recover (here z) (pt x)
  recover_pos _ _ _ _ := B.recover_pos ..
  eval z := B.range (here z)
  move z w := B.lift B (here z) (here w)
  eval_pos _ _ := B.range_pos ..
  move_pos _ _ := B.lift_pos ..

variable {d : ℕ} {B : Gauge Unit} {Γ : (Unit → ℚ) → C ⥤ A} {P : Price A}

lemma slot_budget {V : ℍ → Price C}
    (exact : ∀ x, TriCat.Exact (Γ x))
    (fund : ∀ z, Funded (one d) B Γ P (V z) (here z))
    (ge : ∀ {z p X} (x), (V z).Ge p X →
      P.Ge (p - right (one d) (here z) (real x)) ((Γ x).obj X))
    (low : ∀ {z p X} (x), (V z).Low p X →
      P.Low (p + left (one d) (here z) (real x)) ((Γ x).obj X)) :
    (slot Γ P V).Budget d B.rates where
  exact t := exact (pt t)
  eval_ge {_ _ _} t := by
    rw [← right_pt]
    exact ge (pt t)
  eval_low {_ _ _} t := by
    rw [← left_pt]
    exact low (pt t)
  eval_cost z t := (fund z).eval_mass (here_mem z) (pt t)
  recover_lower z x {r δ} hr hδ := by
    refine ⟨(B.tests (here z) (pt x) r δ).image (· ()), ?_, ?_⟩
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      exact (fund z).near _ hr hδ _ hu ()
    · intro X p e he h
      rw [← left_pt]
      exact (fund z).recover_lower _ hr hδ X p he
        fun u hu => h (u ()) (Finset.mem_image_of_mem _ hu)

  recover_upper z x {r δ} hr hδ := by
    refine ⟨(B.tests (here z) (pt x) r δ).image (· ()), ?_, ?_⟩
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      exact (fund z).near _ hr hδ _ hu ()
    · intro X p e he h
      rw [← right_pt]
      exact (fund z).recover_upper _ hr hδ X p he
        fun u hu => h (u ()) (Finset.mem_image_of_mem _ hu)
  eval z {t R} h := (fund z).range (here_mem z) (x := pt t) (fun _ => h)
  move z w := (fund z).move (here_mem z) (fund w)

lemma View.slot_budget {V} (h : View (one d) Γ P V)
    (fund : ∀ z ∈ upper, Funded (one d) B Γ P (V z) z) :
    (slot Γ P (fun z => V (here z))).Budget d B.rates :=
  Probe.slot_budget h.exact (fun z => fund _ (here_mem z))
    (fun {_ _ _} => h.eval_ge (here_mem _))
    (fun {_ _ _} => h.eval_low (here_mem _))

end OAI.NumberTheory.Langlands.Probe
