module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixPrinciple
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Rotor

/-!
# Real and complex mixing tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

section
variable {ι κ : Type}

lemma dream_entry [DecidableEq ι] (g : Matrix κ κ ℂ) (a b : κ × ι × Bool) :
    (dream ι).mix g a b =
      if a.2.1 = b.2.1 then realify g (a.1,a.2.2) (b.1,b.2.2) else 0 := by
  obtain ⟨p,i,s⟩ := a
  obtain ⟨q,j,t⟩ := b
  simp [dream, complexMix, realify, mixMatrix_eq, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · cases s <;> cases t <;> simp [h]

def parts : ((κ × Bool) × ι) ≃ κ × ι × Bool :=
  (Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (Equiv.prodComm ..))

lemma dream_real (ι : Type) (g : Matrix κ κ ℂ) :
    (dream ι).mix g = Matrix.reindex parts parts (mixMatrix ι (realify g)) := by
  classical
  ext ⟨p,i,s⟩ ⟨q,j,t⟩
  simp [dream_entry, mixMatrix_eq, parts, Matrix.one_apply]

lemma dream_cast (ι : Type) (g : Matrix κ κ ℝ) :
    (dream ι).mix (g.map Complex.ofRealHom) = mixMatrix (ι × Bool) g := by
  classical
  ext ⟨p,i,s⟩ ⟨q,j,t⟩
  rw [dream_entry]
  cases s <;> cases t <;> simp [realify, mixMatrix_eq, Matrix.one_apply]

variable [Fintype κ] [DecidableEq κ]

-- cf. CuspComparison.Lens real_lens
lemma cast_rotate {g : Matrix κ κ ℝ} (h : star g * g = 1) :
    star (g.map Complex.ofRealHom) * g.map Complex.ofRealHom = 1 := by
  rw [Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_map _ (fun _ => by simp),
    ← Matrix.map_mul, ← Matrix.star_eq_conjTranspose, h]
  simp

lemma realify_rotate {g : Matrix κ κ ℂ} (h : star g * g = 1) :
    star (realify g) * realify g = 1 := by
  rw [← realify_star, ← realify_mul, h, realify_one]

end

variable [TensorFacts] [ActionFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

lemma Maxwell_real {x : ComplexState A t ι} (hx : x.Maxwell) :
    x.RMaxwell := by
  intro κ _ _ g h
  rw [← dream_cast]
  exact (mx _).mp hx _ (cast_rotate h)

lemma RMaxwell_toComplex {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.toComplex.Maxwell := by
  classical
  let := Fintype.ofFinite ι
  rw [mx]
  intro κ _ _ g h
  have e : x.toComplex.power κ = (x.power (κ × Bool)).reindex parts := by
    apply address_injective
    simp only [toComplex, address_power, address_reindex, Fintype.prod_prod_type]
    rfl
  rw [e, dream_real, act_reindex (mix_nz _ (realify_rotate h)), hx _ (realify_rotate h)]

end Rotor

theorem MaxwellBridgeLaw.of_prerequisites [TensorFacts] [ActionFacts] : MaxwellBridgeLaw where
  RMaxwell_toComplex := Rotor.RMaxwell_toComplex
  Maxwell_real := Rotor.Maxwell_real

theorem RotorFacts.of_prerequisites : RotorFacts where
  mix_rotate := Rotor.mix_rotate
  mix_det := Rotor.mix_det
  realify_rotate := Rotor.realify_rotate

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
