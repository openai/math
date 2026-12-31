module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MoveTo
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Gauges over subrings and Lang regularity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Profile

variable {n : ℕ} {E Z R : Type} [CommRing R] {B : Subring (Z → R)}

namespace Gauge

/-- Regularity of gauge family (entries and inverse entries). -/
structure Over (B : Subring (Z → R)) (x : Z → Gauge n E R) : Prop where
  entry (e i j) : (fun z => matrix (x z) e i j) ∈ B
  inv_entry (e i j) : (fun z => matrix (x z)⁻¹ e i j) ∈ B

namespace Over

variable {x y : Z → Gauge n E R}

lemma const (h : ∀ a : R, (fun _ => a) ∈ B) (x : Gauge n E R) :
    Over B (fun _ => x) :=
  ⟨fun _ _ _ => h _, fun _ _ _ => h _⟩

lemma inv (h : Over B x) : Over B (fun z => (x z)⁻¹) :=
  ⟨h.inv_entry, fun e i j => by simpa only [inv_inv] using h.entry e i j⟩

private lemma mul_entry (hx : Over B x) (hy : Over B y) (e i j) :
    (fun z => matrix (x z * y z) e i j) ∈ B := by
  have h : (∑ k, (fun z => matrix (x z) e i k) * (fun z => matrix (y z) e k j)) ∈ B :=
    sum_mem fun _ _ => mul_mem (hx.entry ..) (hy.entry ..)
  convert h using 1
  funext z
  rw [map_mul, Pi.mul_apply, Matrix.mul_apply, Finset.sum_apply]
  rfl

lemma mul (hx : Over B x) (hy : Over B y) : Over B (fun z => x z * y z) :=
  ⟨mul_entry hx hy, by simpa only [mul_inv_rev] using mul_entry hy.inv hx.inv⟩

lemma shift (h : Over B x) (σ : E ≃ E) (f : R →+* R)
    (hf : ∀ a ∈ B, (fun z => f (a z)) ∈ B) :
    Over B (fun z => shiftMap σ f (x z)) := by
  refine ⟨fun e i j => hf _ (h.entry (σ.symm e) i j), ?_⟩
  intro e i j
  simp only [← map_inv]
  exact hf _ (h.inv_entry (σ.symm e) i j)

private abbrev ev (B : Subring (Z → R)) (z : Z) : B →+* R :=
  (Pi.evalRingHom _ z).comp B.subtype

private lemma eval (a : Gauge n E B) (h : ∀ z, map (ev B z) a = x z) :
    Over B x := by
  rw [← funext h]
  refine ⟨fun e i j => (matrix a e i j).prop, ?_⟩
  intro e i j
  simp only [← map_inv]
  exact (matrix a⁻¹ e i j).prop

lemma diag (s : Step n E) (u : Z → Rˣ)
    (h : (fun z => (u z).val) ∈ B)
    (h' : (fun z => (u z)⁻¹.val) ∈ B) :
    Over B (fun z => s.diag (u z)) := by
  let v : Bˣ := ⟨⟨_, h⟩, ⟨_, h'⟩,
    Subtype.ext (funext fun z => (u z).mul_inv),
    Subtype.ext (funext fun z => (u z).inv_mul)⟩
  apply eval (s.diag v)
  intro z
  rw [Step.map_diag]
  exact congrArg _ (Units.ext rfl)

lemma upper (s : Step n E) (f : Z → s.UpperIdx → R)
    (h : ∀ i, (fun z => f z i) ∈ B) :
    Over B (fun z => s.upper (f z)) :=
  eval (s.upper (fun i => ⟨_, h i⟩)) (fun _ => Step.map_upper ..)

variable {I : ℝ → Ideal R}

lemma limit
    (lim : ∀ a, (∀ d : ℝ, 0 < d → ∃ b ∈ B, ∀ z, a z - b z ∈ I d) → a ∈ B)
    (app : ∀ d : ℝ, 0 < d → ∃ b, Over B b ∧ ∀ z, Congr (I d) (x z) (b z)) :
    Over B x := by
  constructor
  · intro e i j
    refine lim _ (fun d hd => ?_)
    obtain ⟨b, hb, hb'⟩ := app d hd
    exact ⟨_, hb.entry e i j, fun z => congr_iff.mp (hb' z) e i j⟩
  · intro e i j
    refine lim _ (fun d hd => ?_)
    obtain ⟨b, hb, hb'⟩ := app d hd
    exact ⟨_, hb.inv_entry e i j, fun z => congr_iff.mp (hb' z).inv e i j⟩

/-- Bootstrap regularity by iterating a depth contraction. -/
lemma bootstrap
    (lim : ∀ a, (∀ d : ℝ, 0 < d → ∃ b ∈ B, ∀ z, a z - b z ∈ I d) → a ∈ B)
    (anti : Antitone I) {p d : ℝ} (hp : 1 < p) (hd : 0 < d)
    (init : ∃ b, Over B b ∧ ∀ z, Congr (I d) (x z) (b z))
    (T : (Z → Gauge n E R) → (Z → Gauge n E R))
    (reg : ∀ b, Over B b → Over B (T b))
    (step : ∀ b z r, 0 < r → Congr (I r) (x z) (b z) → Congr (I (p * r)) (x z) (T b z)) :
    Over B x := by
  refine limit lim (fun r _ => ?_)
  have app (k : ℕ) : ∃ b, Over B b ∧ ∀ z, Congr (I (p ^ k * d)) (x z) (b z) := by
    induction k with
    | zero => simpa using init
    | succ k ih =>
      obtain ⟨b, hb, hb'⟩ := ih
      rw [pow_succ', mul_assoc]
      have : 0 < p := zero_lt_one.trans hp
      exact ⟨_, reg _ hb, fun z => step _ _ _ (by positivity) (hb' z)⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / d) hp
  obtain ⟨b, hb, hb'⟩ := app k
  exact ⟨_, hb, fun z => (hb' z).mono (anti ((div_lt_iff₀ hd).mp hk).le)⟩

end Over
end Gauge

open Gauge

variable {P : Profile n E} {A : Type} [CommRing A] [Algebra A R]

local notation "ι" => algebraMap A R

namespace Profile.VertexData

/-- Regularity after passing to ambient ring. -/
structure Lift (B : Subring (Z → R)) (v : Z → P.VertexData A) : Prop where
  before (i : P.Panel) : Over B (fun z => Gauge.map ι ((v z).before i))
  last : Over B (fun z => Gauge.map ι (v z).last)

lemma Lift.const (h : ∀ a : R, (fun _ => a) ∈ B) (v : P.VertexData A) :
    Lift B (fun _ => v) :=
  ⟨fun _ => .const h _, .const h _⟩

lemma Lift.shift {v : Z → P.VertexData A} (h : Lift B v)
    (u : Z → P.SliceIdx → A) (hu : ∀ i, (fun z => ι (u z i)) ∈ B) :
    Lift B (fun z => (v z).shift (u z)) := by
  refine ⟨fun i => ?_, h.last⟩
  simp only [before_shift, map_mul, Step.map_upper]
  exact (h.before i).mul (.upper _ _ (fun _ => hu _))

end Profile.VertexData

namespace Tags.Framed

variable {I : ℝ → Ideal R} {Q : Z → Tags P A R} {p : ℝ}

structure Lift (B : Subring (Z → R)) (x : ∀ z, (Q z).Framed) : Prop where
  lat (j : P.Vertex) : Over B (fun z => (x z).latFrame j)
  aux (i : P.Aux) : Over B (fun z => (x z).auxFrame i)

theorem lift
    (const : ∀ a : R, (fun _ => a) ∈ B)
    (lim : ∀ a, (∀ d : ℝ, 0 < d → ∃ b ∈ B, ∀ z, a z - b z ∈ I d) → a ∈ B)
    (F : ∀ g, Over B g → Over B (fun z => (Q z).F (g z)))
    (tag : ∀ i, (fun z => ((Q z).z i).val) ∈ B)
    (inv : ∀ i, (fun z => ((Q z).z i)⁻¹.val) ∈ B)
    (ok : ∀ z, (Q z).DepthOK I p)
    (x : ∀ z, (Q z).Framed)
    (data : VertexData.Lift B (fun z => (x z).data))
    {d : ℝ} (hd : 0 < d) (o : Z) (g : Gauge n E R)
    (hg : ∀ z, Congr (I d) (x z).close g) :
    Lift B x := by
  let v := fun z => VertexData.map ι (x z).data
  have move (i) : Over B (fun z => (v z).move (Q z).z i) :=
    (data.before i).mul (.diag (P.step i) _ (tag i) (inv i))
  have travel (j) : Over B (fun z => (v z).travel (Q z).z j) := by
    induction j using Fin.induction with
    | zero => exact .const const 1
    | succ i ih => exact ih.mul (move (.inl i))
  have trip : Over B (fun z => (Q z).trip (x z).data) :=
    (travel (Fin.last _)).mul data.last
  have close : Over B (fun z => (x z).close) := by
    refine Over.bootstrap lim (ok o).anti (ok o).one_lt hd ⟨_, .const const g, hg⟩
      (fun b z => (Q z).F (b z) * (Q z).trip (x z).data)
      (fun _ h => (F _ h).mul trip) ?_
    intro b z r hr h
    rw [(x z).lang]
    exact ((ok z).F_congr hr h).mul (.refl ..)
  exact ⟨fun j => (F _ close).mul (travel j), fun i => move (.inr i)⟩

end Tags.Framed
end OAI.NumberTheory.Langlands.LatticeModifications
