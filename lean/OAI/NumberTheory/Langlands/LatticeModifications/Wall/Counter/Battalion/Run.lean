module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Pixel

/-! # The eventual measurement ring -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
open AG Space _root_.CategoryTheory Farm Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type}

variable {B : Battalion S σ} {i j k : B.I} [B.Rich] [Finite σ]

open scoped RingTheory
open GD

abbrev Run (i : B.I) (s : Region i) := (B.q i).desk.Poly ⧸ faded i s

def run (i : B.I) (s : Region i) : (B.q i).desk.Poly →ₐ[ℂ] Run i s :=
  Ideal.Quotient.mkₐ _ _

variable {s : Region i} {t : Region j} {u : Region k}

lemma run_zero {x} : run i s x = 0 ↔ Fades i s x := Ideal.Quotient.eq_zero_iff_mem

lemma run_eq {x y} : run i s x = run i s y ↔ Fades i s (x-y) := by
  rw [← run_zero,map_sub,sub_eq_zero]

lemma run_surjective : Function.Surjective (run i s) := Ideal.Quotient.mk_surjective

def Move.runMap (f : B.Move i j) (h : t ⊆ f.region s) :
    Run i s →ₐ[ℂ] Run j t :=
  Ideal.Quotient.liftₐ _ ((run j t).comp f.poly) fun _ m =>
    run_zero.mpr ((Fades.move m f).mono h)

@[simp] lemma Move.runMap_run (f : B.Move i j) (h : t ⊆ f.region s) (x) :
    f.runMap h (run i s x) = run j t (f.poly x) := rfl

def runDeriv (i : B.I) (s : Region i) : ((B.q i).ι → ℝ) →ₗ[ℝ] Run i s :=
  ((run i s).toLinearMap.restrictScalars ℝ).comp ((Euler.dir.restrictScalars ℝ).comp rc)


lemma run_deriv (v) : run i s ((B.q i).desk.deriv v) = runDeriv i s v := rfl

lemma Move.runMap_deriv (f : B.Move i j) (h : t ⊆ f.region s) (v) :
    f.runMap h (runDeriv i s v) = runDeriv j t (f.vec v) := by
  rw [← run_deriv,Move.runMap_run]
  exact congrArg (run j t) (f.hom.poly_deriv _)


private lemma extend {V W Z : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (f : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] Z) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ k : W →ₗ[ℝ] Z, ∀ v, k (f v) = g v := by
  obtain ⟨k,e⟩ := ((LinearMap.ker f |>.liftQ g h).comp
    f.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨k,fun v => ?_⟩
  simpa using DFunLike.congr_fun e (f.quotKerEquivRange ((LinearMap.ker f).mkQ v))

section
variable (i) (s : (B.q i).Pixel)

lemma exists_price :
    ∃ p : EPicR s.gd →ₗ[ℝ] Run i s.set,
      ∀ v, p ((B.q i).value s v) = runDeriv i s.set v :=
  extend _ _ fun _ h => run_zero.mpr (fades_of_value h)

/-- Canonical price on measured lines. Arbitrary linear extension to
unmeasured classes. -/
def price := (exists_price i s).choose

@[simp] lemma price_value (v) :
    price i s ((B.q i).value s v) = runDeriv i s.set v :=
  (exists_price i s).choose_spec _

abbrev measured := LinearMap.range ((B.q i).value s)
end

section
variable {s : (B.q i).Pixel} {t : (B.q j).Pixel}

abbrev Move.read (f : B.Move i j) (h : t ≤ f.pixel s) :=
  f.runMap (s:=s.set) (t:=t.set) h

lemma Move.measures (f : B.Move i j) (h : t ≤ f.pixel s) {x} (hx : x ∈ measured i s) :
    EPicR.pull (f.toGD h) x ∈ measured j t := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨_, f.value h v⟩

lemma Move.read_price (f : B.Move i j) (h : t ≤ f.pixel s) {x} (hx : x ∈ measured i s) :
    f.read h (price i s x) = price j t (EPicR.pull (f.toGD h) x) := by
  obtain ⟨v,rfl⟩ := hx
  rw [← f.value,price_value,price_value]
  exact f.runMap_deriv _ _

lemma zero_of_later {x : Run i s.set}
    (h : Later i (fun _ f => f.read (s:=s) le_rfl x = 0)) : x = 0 := by
  obtain ⟨x,rfl⟩ := run_surjective x
  exact run_zero.mpr (.later (h.mono fun _ _ => run_zero.mp))

lemma Run_empty (h : s.set = ∅) (x : Run i s.set) : x = 0 := by
  obtain ⟨x,rfl⟩ := run_surjective x
  exact run_zero.mpr (by rw [h]; exact .empty)
end


namespace Move
variable {s : (B.q i).Pixel} {t u : (B.q j).Pixel}
  (f : B.Move i j) {x : Run i s.set}

lemma read_cover [FloorAPI R.k] (c : t ⊔ u = f.pixel s)
    (p : f.read (show t ≤ f.pixel s by rw [← c]; exact le_sup_left) x = 0)
    (q : f.read (show u ≤ f.pixel s by rw [← c]; exact le_sup_right) x = 0) :
    f.read (s:=s) le_rfl x = 0 := by
  obtain ⟨x,rfl⟩ := run_surjective x
  change run _ _ _ = 0
  apply run_zero.mpr
  rw [← c]
  exact Fades.union (run_zero.mp p) (run_zero.mp q)

lemma read_factor (a : t ≤ f.pixel s) (b : u ≤ f.pixel s)
    (z : f.read b x = 0) (d : (B.q j).E)
    (c : t.set ∩ (B.q j).extent d ⊆ u.set) :
    runDeriv j t.set ((B.q j).desk.v d) * f.read a x = 0 := by
  obtain ⟨x,rfl⟩ := run_surjective x
  rw [← run_deriv]
  unfold read
  erw [runMap_run,← map_mul]
  exact run_zero.mpr (.factor ((run_zero.mp z).mono c))

end Move
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
