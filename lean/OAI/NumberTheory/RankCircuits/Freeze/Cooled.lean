/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Safe
public import OAI.NumberTheory.RankCircuits.Rectangle.FlightPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Square

variable {z : Archive}
open EC


@[internal] def UnitOver {K : NF} (p : HPrime) (x : K.K) : Prop :=
  x ≠ 0 ∧ ★(∀ σ : FinEmb K.K p, ‖σ x‖ = 1)

@[internal] def Cooled (p : HPrime) (u : Swarm z) : Prop :=
  ∀ σ i q, UnitOver p (u σ i q)

variable {p : HPrime} {u v : Swarm z}

theorem Signal.cooled {r} (h : Signal r u) (hp : TestPrime z.E p) :
    Cooled p u := by
  intro σ i q
  have g := (h σ i).2 q
  standardize with g hp
  exact ⟨g.ne,g.unit hp⟩

theorem Safe.cooled (h : Safe u) (hp : TestPrime z.E p) :
    Cooled p u := Signal.cooled h hp

theorem Cooled.inv (h : Cooled p u) : Cooled p u⁻¹ := by
  standardize with h
  intro σ i q
  simp only [Pi.inv_apply]
  exact ⟨inv_ne_zero (h σ i q).1,
    fun τ => by rw [map_inv₀,norm_inv,(h σ i q).2,inv_one]⟩

theorem Cooled.mul_inv (h : Cooled p u) : u * u⁻¹ = 1 := by
  standardize with h; funext σ i q; exact mul_inv_cancel₀ (h σ i q).1

theorem Cooled.mul (h : Cooled p u) (g : Cooled p v) : Cooled p (u*v) := by
  standardize with h g
  intro σ i q
  simp only [Pi.mul_apply]
  exact ⟨mul_ne_zero (h σ i q).1 (g σ i q).1,
    fun τ => by rw [map_mul,norm_mul,(h σ i q).2,(g σ i q).2,mul_one]⟩

theorem Keys.floor_mat {E : Env} {j : Job E} {L : Type*} [Finite L]
    (a : Keys.Action j L) {p : Nat.Primes} (hp : j.Test p)
    (v : FinEmb j.K p) {u : Keys.Board j → j.K} {t : ℝ}
    (h : ∀ q, ‖v (u q)‖ ≤ t) (x y : L) :
    ‖v (Keys.mat a u x y)‖ ≤ t := by
  classical
  let := Fintype.ofFinite L
  rw [← spec_mat]
  refine (Keys.spec a).finEmb_of_relPrime v ?_ h _ _
  rw [spec_den]
  exact (((E.clean_coprime hp.1).pow_right j.k).pow_right _).pow_right _


theorem Console.integral {E : Env} {p : HPrime} {L C : Obj} [f : HFinite L]
    (a : Console E L) (hp : TestPrime E p) {w : C ⟶ᵢ Wave E}
    (h : ∀ i q, UnitOver p (w i q)) :
    (field E).IntegralAt p (a.cast w) := by
  standardize with h hp f
  classical
  intro v i j
  rw [Pas.bundle_apply]; split
  · exact Keys.floor_mat _ hp v (fun q => ((h i.1 q).2 v).le) ..
  · simp

variable (T : Torch z)

theorem Cooled.integral (h : Cooled p u) (hp : TestPrime z.E p) (σ) :
    z.k.IntegralAt p (T.branch u σ) := by
  rw [T.branch_apply]; exact T.keys.integral hp (h σ)


@[internal] def Still (K : NF) (p : HPrime) : Prop :=
  ★(∀ (v : FinEmb K.K p) g, IsInertia v g → g = 1)

theorem test_still {E : Env} {p : HPrime} (h : TestPrime E p) :
    Still (field E) p := by
  standardize with h; exact EC.Job.unr _ h.1



theorem Still.coherent {s : Station} (h : Still s.k p) (A : s.localMat p) :
    s.Coherent A := by
  standardize with h
  intro v g σ hg; rw [h v g hg,one_mul]

open HX
set_option synthInstance.maxSize 4096

theorem flies_integral {s : Station} (h : Still s.k p) (x m)
    {A : s.branch} (ha : ∀ σ, s.k.IntegralAt p (A σ)) :
    s.FliesB x p m m A := by
  apply s.flies_coherent _ (h.coherent _) le_rfl le_rfl
  standardize with ha
  intro v σ i j
  exact ha σ (v.comp σ.toRingHom) i j

theorem Cooled.flies (h : Cooled p u) (hp : TestPrime z.E p) (x m) :
    z.main.FliesB x p m m (T.branch u) :=
  flies_integral (test_still hp) x m (h.integral T hp)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
