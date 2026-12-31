module

public import OAI.NumberTheory.Langlands.Witt.Frame

/-!
# Extending homomorphisms on the frame ring

Includes Frobenius.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt.Frame

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

local notation "L" => Laurent p (unitBall R)
local notation "J" => Laurent.bracket p R

variable {T : Type*} [CommRing T]

section finite

variable (s : ℝ) (f : Laurent p (unitBall R) →+* T) (hf : ∀ a ∈ Laurent.bracket p R s, f a = 0)

/-- Extend a homomorphism factoring through a fixed depth. -/
public def liftAt : Frame p R →+* T :=
  (Ideal.Quotient.lift (J s) f hf).comp (eval s)

include hf

@[simp] public lemma liftAt_of (a : L) : liftAt s f hf (of a) = f a := by
  rw [liftAt, RingHom.comp_apply, eval_of, Ideal.Quotient.lift_mk]

public lemma liftAt_eq_zero {x : Frame p R} (hx : x ∈ ideal p R s) :
    liftAt s f hf x = 0 := by
  rw [liftAt, RingHom.comp_apply, mem_ideal.mp hx, map_zero]

end finite

public lemma hom_ext_at (s : ℝ) (f g : Frame p R →+* T)
    (hf : ∀ x ∈ ideal p R s, f x = 0) (hg : ∀ x ∈ ideal p R s, g x = 0)
    (h : ∀ a : L, f (of a) = g (of a)) (x : Frame p R) :
    f x = g x := by
  obtain ⟨a, ha⟩ := approx x s
  replace hf := hf _ ha
  replace hg := hg _ ha
  rw [map_sub, sub_eq_zero] at hf hg
  rw [hf, hg, h]

variable {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S]
  [NormPowClass S] [CharP S p] [PerfectRing S p]

section lift

variable (d : ℝ → ℝ) (f : Laurent p (unitBall R) →+* Frame p S)
variable (hf : ∀ s, ∀ a ∈ Laurent.bracket p R (d s), f a ∈ ideal p S s)

include hf

private theorem exists_lift :
    ∃ g : Frame p R →+* Frame p S, (∀ a, g (of a) = f a) ∧
      (∀ s, ∀ x ∈ ideal p R (d s), g x ∈ ideal p S s) := by
  let ft (s) := liftAt (d s) ((eval s).comp f) (hf s)
  have hft (s) (x) (a) (ha : x - of a ∈ ideal p R (d s)) :
      ft s x = eval s (f a) := by
    have hz : ft s (x - of a) = 0 := liftAt_eq_zero _ _ _ ha
    rw [map_sub, sub_eq_zero] at hz
    rw [hz]; exact liftAt_of _ _ _ _
  have he (x) : ∃ y, ∀ s, eval s y = ft s x := by
    apply exists_eval
    intro s t h
    obtain ⟨a,ha⟩ := approx x (max (d s) (d t))
    rw [hft s x a (ideal_anti (le_max_left _ _) ha),
      hft t x a (ideal_anti (le_max_right _ _) ha), factor_eval h]
  choose g hg using he
  let g' : Frame p R →+* Frame p S :=
    { toFun := g
      map_zero' := ext_eval fun s => by simp [hg]
      map_one' := ext_eval fun s => by simp [hg]
      map_add' := fun _ _ => ext_eval fun s => by simp [hg]
      map_mul' := fun _ _ => ext_eval fun s => by simp [hg] }

  refine ⟨g', fun a => ext_eval fun s => (hg _ s).trans ?_, fun s x hx => ?_⟩
  · exact liftAt_of _ _ _ _
  · change eval s (g x) = 0
    rw [hg]
    exact liftAt_eq_zero _ _ _ hx

/-- Extend a ring homomorphism with given depth control. -/
public def lift : Frame p R →+* Frame p S :=
  (exists_lift d f hf).choose

@[simp] public lemma lift_of (a : L) : lift d f hf (of a) = f a :=
  (exists_lift d f hf).choose_spec.1 a

public lemma lift_mem {s : ℝ} {x : Frame p R} (hx : x ∈ ideal p R (d s)) :
    lift d f hf x ∈ ideal p S s :=
  (exists_lift d f hf).choose_spec.2 s x hx

end lift

public lemma hom_ext (d : ℝ → ℝ) {f g : Frame p R →+* Frame p S}
    (hf : ∀ s, ∀ x ∈ ideal p R (d s), f x ∈ ideal p S s)
    (hg : ∀ s, ∀ x ∈ ideal p R (d s), g x ∈ ideal p S s)
    (h : ∀ a : L, f (of a) = g (of a)) : f = g :=
  RingHom.ext fun _ => ext_eval fun s =>
    hom_ext_at (d s) ((eval s).comp f) ((eval s).comp g) (hf s) (hg s) (by simp [h]) _


private lemma pmul (s : ℝ) : (p : ℝ)*(s/p) = s :=
  mul_div_cancel₀ _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

private def forward : Frame p R →+* Frame p R :=
  lift (fun s => s/p) (of.comp Laurent.frob.toRingHom) fun s a ha => by
    change of (Laurent.frob a) ∈ _
    rwa [of_mem_ideal, ← pmul (p := p) s, Laurent.frob_mem_bracket]

private lemma forward_mem {s : ℝ} {x : Frame p R} (hx : x ∈ ideal p R s) :
    forward x ∈ ideal p R (p*s) := by
  unfold forward
  apply lift_mem
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simpa [hp] using hx

private def backward : Frame p R →+* Frame p R :=
  lift (fun s => p*s) (of.comp Laurent.frob.symm.toRingHom) fun s a ha => by
    change of (Laurent.frob.symm a) ∈ _
    rwa [of_mem_ideal, ← Laurent.frob_mem_bracket, RingEquiv.apply_symm_apply]

private lemma backward_mem {s : ℝ} {x : Frame p R} (hx : x ∈ ideal p R (p*s)) :
    backward x ∈ ideal p R s := by
  unfold backward
  exact lift_mem _ _ _ hx

/-- Frobenius on the ring of frames. -/
public def frob : Frame p R ≃+* Frame p R :=
  RingEquiv.ofRingHom forward backward
    (hom_ext id (fun s x hx => by
      rw [← pmul (p := p) s]
      exact forward_mem (backward_mem (by rwa [pmul])))
      (fun _ _ h => h) (by simp [forward, backward]))

    (hom_ext id (fun _ _ h => backward_mem (forward_mem h))
      (fun _ _ h => h) (by simp [forward, backward]))

public section

lemma frob_mem_ideal {x : Frame p R} {s : ℝ} :
    frob x ∈ ideal p R (p*s) ↔ x ∈ ideal p R s := by
  refine ⟨fun h => ?_, forward_mem⟩
  have : frob.symm (frob x) ∈ ideal p R s := backward_mem h
  rwa [RingEquiv.symm_apply_apply] at this

@[simp] lemma frob_of (a : L) : frob (of a) = of (Laurent.frob a) := by
  change forward (of a) = _
  simp [forward]

@[simp] lemma frob_algebraMap (a : WittVector p (unitBall R)) :
    frob (algebraMap _ (Frame p R) a) = algebraMap _ (Frame p R) (Witt.frob a) := by
  rw [algebraMap_eq, frob_of, laurent_frob_of]
  rfl

end
end OAI.NumberTheory.Langlands.Witt.Frame
