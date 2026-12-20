module
public import OAI.NumberTheory.RankCircuits.LT.Match.Center
public import OAI.NumberTheory.RankCircuits.LT.Holo.Halo

/-! Center projector on periodic functions via Holo averaging. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

/-- Invariance by principal scalars and the discrete split generator. -/
structure Pith (s : ℝ) (f : (Ade K)ˣ → ℂ) : Prop where
  rat (a : Kˣ) (x) : f (Ade.diagU a * x) = f x
  dial (x) : f (Ade.dial K s * x) = f x

structure Cap (s : ℝ) (S : Set (Ade K)ˣ) (C : Amp (Ade K)ˣ) : Prop where
  has : Ade.dial K s ∈ S
  self : star C = C
  around : C.Within S
  mass : C.mass = 1
  shift {f} : Continuous f → Pith s f →
    ∀ z ∈ S, C (fun x => f (z*x)) = C f

def Dome (K : Type) [Field K] [NumberField K] (s : ℝ) : Prop :=
  ∃ B : Set (Ade K)ˣ, IsCompact B ∧ ∀ x, ∃ a j, Ade.diagU a * Ade.dial K s ^ (j : ℤ) * x ∈ B

namespace Cap

variable {s : ℝ} {S : Set (Ade K)ˣ} {C : Amp (Ade K)ˣ}

-- As in Kernel.GroundFloor periodic_of.
private lemma iter {f : (Ade K)ˣ → ℂ} (h : Pith s f) (x) (j : ℤ) :
    f (Ade.dial K s ^ j * x) = f x := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, mul_assoc, h.dial, ih]
  | pred j ih =>
    rw [← h.dial, ← mul_assoc, ← zpow_one_add, ← add_sub_assoc, add_sub_cancel_left, ih]

lemma exists_cap (hd : Dome K s) : ∃ C : Amp (Ade K)ˣ, Cap s Set.univ C := by
  obtain ⟨B,hB,e⟩ := hd
  obtain ⟨A,hA⟩ := exists_halo (P:=Pith s) B hB (by
    intro x
    obtain ⟨a,j,m⟩ := e x
    exact ⟨_,m,fun f hf z => by rw [mul_left_comm z _ x, mul_assoc, hf.rat, iter hf]⟩)
  have mass : A.mass = 1 := hA.mass
  refine ⟨A*star A,trivial,by rw [star_mul, star_star], within_univ _,
    by rw [mass_mul, mass_star, mass, star_one, mul_one], ?_⟩
  intro f hf h z _
  rw [mul_apply _ _ (by fun_prop), mul_apply _ _ hf]
  simp only [← mul_assoc]
  apply hA.shift (f:=fun x => star A (fun y => f (x*y))) (by fun_prop)
  exact ⟨fun a x => by simp only [mul_assoc, h.rat], fun x => by simp only [mul_assoc, h.dial]⟩

lemma down {t : Flight K E} {u : ℝ} {A : Amp (Ade E)ˣ} (a : Cap s Set.univ A)
    (e : t.NAU (Ade.dial E s) = Ade.dial K u) :
    Cap u (Set.range t.NAU) (carry t A) where
  has := ⟨_, e⟩
  self := by rw [← map_star, a.self]
  around := (a.around.push t.NAU).mono (Set.image_subset_range ..)
  mass := (mass_push _ (continuous_send t)).trans a.mass
  shift := by
    rintro f hf h _ ⟨z,rfl⟩
    simp only [carry, pushHom_apply]
    rw [push_apply _ (continuous_send t) (by fun_prop), push_apply _ (continuous_send t) hf]
    simp only [← map_mul]
    refine a.shift (hf.comp (continuous_send t)) ⟨?_,?_⟩ z trivial
    · intro y x
      have n : t.NAU (Ade.diagU y) = Ade.diagU (Units.map t.N y) :=
        Units.ext (Ade.normMap_diag t.i y)
      simp only [Function.comp_apply, map_mul, n, h.rat]
    · intro x
      simp only [Function.comp_apply, map_mul, e, h.dial]

lemma self_bell (c : Cap s S C) : star (bell C) = bell C := by rw [← map_star, c.self]

lemma bell_act {f : GL2 (Ade K) → ℂ} (C : Amp (Ade K)ˣ) (hf : Continuous f) (g) :
    (bell C).act f g = C (fun z => f (GL2.scalar z * g)) := by
  rw [act_eq, bell, pushHom_apply, push_apply _ GL2.continuous_scalar (by fun_prop)]
  exact congrArg _ (funext fun z => congrArg f (GL2.scalar_commute g z).symm.eq)

end Cap

def Core (S : Set (Ade K)ˣ) (f : GL2 (Ade K) → ℂ) : Prop :=
  ∀ z ∈ S, ∀ g, f (GL2.scalar z * g) = f g

namespace Cap

variable {s : ℝ} {S : Set (Ade K)ˣ} {C : Amp (Ade K)ˣ}
  {f : GL2 (Ade K) → ℂ}

lemma preserve (c : Cap s S C) (hf : Continuous f) (h : Core S f) :
    (bell C).act f = f := by
  funext g
  rw [bell_act C hf]
  exact (c.around (by fun_prop) continuous_const (fun z hz => h z hz g)).trans
    (by rw [eval_const, c.mass, one_mul])

lemma enforce (c : Cap s S C) (hf : Continuous f)
    (hr : ∀ (x : Kˣ) g, f (GL2.scalar (Ade.diagU x) * g) = f g)
    (hd : ∀ g, f (GL2.scalar (Ade.dial K s) * g) = f g) :
    Core S ((bell C).act f) := by
  intro z hz g
  rw [bell_act C hf, bell_act C hf]
  simp only [← mul_assoc, ← map_mul, mul_comm _ z]
  refine c.shift (f:=fun x => f (GL2.scalar x * g)) (by fun_prop) ⟨?_,?_⟩ _ hz
  · intro x y; rw [map_mul, mul_assoc, hr]
  · intro y; rw [map_mul, mul_assoc, hd]

end Cap

lemma Core.after {S : Set (Ade K)ˣ} {f : GL2 (Ade K) → ℂ} (h : Core S f)
    (A : Amp (GL2 (Ade K))) : Core S (A.act f) :=
  fun z hz g => by simp only [act_eq, mul_assoc, h z hz]

end OAI.NumberTheory.RankCircuits.LT.Match
