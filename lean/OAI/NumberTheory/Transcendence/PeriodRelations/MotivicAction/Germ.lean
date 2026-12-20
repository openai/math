module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformMotion
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence.PeriodRelations
open MumfordTate.JLift.Uniform

namespace MotivicAction

variable (R : Type) [CommRing R]

/-- Neighborhoods of the identity for pointwise convergence in
the discrete topology. -/
def near : Filter (R →+* R) :=
  ⨅ x, 𝓟 {σ | σ x = x}

variable {R}

theorem tendsto_near {I : Type*} {l : Filter I} {σ : I → (R →+* R)} :
    Tendsto σ l (near R) ↔ ∀ x : R, ∀ᶠ i in l, σ i x = x := by
  rw [near, tendsto_iInf]
  simp only [tendsto_principal]
  rfl

theorem eventually_fix (x : R) : ∀ᶠ σ in near R, σ x = x :=
  tendsto_near.mp tendsto_id x

theorem pure_le_near : pure (RingHom.id R) ≤ near R :=
  tendsto_id'.mp (tendsto_near.mpr (fun _ => eventually_pure.mpr rfl))

def motion (R : Type) [CommRing R] : Motion (near R) Sp.map :=
  (Motion.exists_of_ring _ id eventually_fix).some

end MotivicAction

variable {R S : Type} [CommRing R] [CommRing S]
variable {X Y : Scheme.{0}}

/-- For `π` fp, a germ in small `σ`. No guarantees on junk values. -/
def nudge (π : X ⟶ Sp R) (σ : R →+* R) : X ⟶ X :=
  (MotivicAction.motion R).act π σ

namespace MotivicAction

variable (π : X ⟶ Sp R) [IsFP π]

theorem over : ∀ᶠ σ in near R, nudge π σ ≫ π = π ≫ Sp.map σ :=
  (motion R).base π

theorem absolute (f : X ⟶ Y) [LocallyOfFinitePresentation (terminal.from Y)] :
    ∀ᶠ σ in near R, nudge π σ ≫ f = f :=
  (motion R).absolute π f

theorem comm (ρ : Y ⟶ Sp R) [IsFP ρ] (f : X ⟶ Y) (h : f ≫ ρ = π) :
    ∀ᶠ σ in near R, nudge π σ ≫ f = f ≫ nudge ρ σ :=
  (motion R).comm π ρ f h

open Spread

theorem anchor :
    ∃ (Z B : Scheme.{0}) (g : Z ⟶ B) (a : X ⟶ Z) (b : Sp R ⟶ B),
      IsPullback a π g b ∧ IsFP (terminal.from Z) ∧ IsFP (terminal.from B) := by
  have : Approximation.{0} := Approximation.assemblyStep
  obtain ⟨i,hi,Z,g,a,hg,sq⟩ := (@Approximation.descends _ _ _ _ _ (RingTower.fg ℤ R).spec _ _ π
    (inferInstanceAs (IsFP π))).exists_stage
  obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  have := RingTower.finiteType_fg ℤ R i
  let B := (RingTower.fg ℤ R).spec.obj i
  have : IsFP (terminal.from B) :=
    Tower.isFP_spec_finiteType (Algebra.adjoin ℤ (i : Set R))
  refine ⟨Z,B,g,a,_,sq,?_,this⟩
  rw [terminal.hom_ext (terminal.from Z) (g ≫ terminal.from B)]
  infer_instance

theorem sp (R : Type) [CommRing R] :
    ∀ᶠ σ in near R, nudge (𝟙 (Sp R)) σ = Sp.map σ := by
  filter_upwards [over (𝟙 (Sp R))] with σ h
  simpa using h

theorem cart : ∀ᶠ σ in near R, IsPullback (nudge π σ) π π (Sp.map σ) := by
  obtain ⟨Z,B,g,a,b,sq,_,_⟩ := anchor π
  filter_upwards [over π, absolute π a, absolute (𝟙 _) b, sp R] with σ h ha hb hs
  rw [hs] at hb
  refine IsPullback.of_right ?_ h sq
  rwa [ha, hb]

/-- Uniqueness criterion via equality against absolute tests. -/
theorem eventually_ext {I : Type*} {l : Filter I} (f g : I → (Y ⟶ X))
    (base : ∀ᶠ i in l, f i ≫ π = g i ≫ π)
    (test : ∀ {Z : Scheme.{0}} [IsFP (terminal.from Z)] (a : X ⟶ Z),
      ∀ᶠ i in l, f i ≫ a = g i ≫ a) :
    ∀ᶠ i in l, f i = g i := by
  obtain ⟨Z,B,_,a,_,sq,_,_⟩ := anchor π
  filter_upwards [base, test a] with i h k
  exact sq.hom_ext k h

theorem comm_over (ρ : Y ⟶ Sp S) [IsFP ρ]
    (f : X ⟶ Y) (u : Sp R ⟶ Sp S) (e : f ≫ ρ = π ≫ u)
    {I : Type*} {l : Filter I} {σ : I → (R →+* R)} {τ : I → (S →+* S)}
    (hσ : Tendsto σ l (near R)) (hτ : Tendsto τ l (near S))
    (h : ∀ᶠ i in l, Sp.map (σ i) ≫ u = u ≫ Sp.map (τ i)) :
    ∀ᶠ i in l, nudge π (σ i) ≫ f = f ≫ nudge ρ (τ i) := by
  apply eventually_ext ρ
  · filter_upwards [h, hσ.eventually (over π), hτ.eventually (over ρ)] with i hi h₁ h₂
    rw [Category.assoc, Category.assoc, e, ← Category.assoc, h₁, h₂, ← Category.assoc f,
      e, Category.assoc, Category.assoc, hi]
  · intro Z _ a
    filter_upwards [hσ.eventually (absolute π (f ≫ a)), hτ.eventually (absolute ρ a)]
      with i h₁ h₂
    rw [Category.assoc, h₁, Category.assoc, h₂]

theorem near_id {I : Type*} {l : Filter I} :
    Tendsto (fun _ => RingHom.id R) l (near R) :=
  tendsto_near.mpr (fun _ => Eventually.of_forall (fun _ => rfl))

theorem id : nudge π (RingHom.id R) = 𝟙 X := by
  obtain ⟨Z,B,_,a,_,sq,_,_⟩ := anchor π
  have h := eventually_pure.mp (((over π).and (absolute π a)).filter_mono pure_le_near)
  exact sq.hom_ext (by rw [h.2, Category.id_comp]) (by simp [h.1])

/-- If the family descends and the base map is eventually invariant,
then nudge commutes with the descent map. (No absolute finiteness required.
In the Cartesian case this characterizes nudge.) -/
theorem desc (ρ : Y ⟶ Sp S) [IsFP ρ] (f : X ⟶ Y) (u : Sp R ⟶ Sp S)
    (e : f ≫ ρ = π ≫ u)
    {I : Type*} {l : Filter I} {σ : I → (R →+* R)} (hσ : Tendsto σ l (near R))
    (h : ∀ᶠ i in l, Sp.map (σ i) ≫ u = u) :
    ∀ᶠ i in l, nudge π (σ i) ≫ f = f := by
  simpa [id] using comm_over π ρ f u e hσ near_id (by simpa using h)

theorem eventually_near {P : (R →+* R) → Prop} :
    (∀ᶠ σ in near R, P σ) ↔ ∃ s : Set R, s.Finite ∧ ∀ σ : R →+* R, (∀ x ∈ s, σ x = x) → P σ := by
  constructor
  · intro h
    obtain ⟨s,hs,V,hv,e⟩ := mem_iInf.mp h
    refine ⟨s,hs, fun σ hσ => ?_⟩
    change σ ∈ {σ | P σ}
    rw [e, Set.mem_iInter]
    exact fun x => mem_principal.mp (hv x) (hσ x x.property)
  · rintro ⟨s,hs,h⟩
    exact (hs.eventually_all.mpr (fun x _ => eventually_fix x)).mono h

/-- Multiplicativity holds on some pointwise stabilizer. -/
theorem comp_nhd :
    ∃ s : Set R, s.Finite ∧
      ∀ σ τ : R →+* R, (∀ x ∈ s, σ x = x) → (∀ x ∈ s, τ x = x) →
        nudge π (σ.comp τ) = nudge π σ ≫ nudge π τ := by
  obtain ⟨Z,B,_,a,_,sq,_,_⟩ := anchor π
  obtain ⟨s,hs,h⟩ := eventually_near.mp ((over π).and (absolute π a))
  refine ⟨s,hs,?_⟩
  intro σ τ hσ hτ
  have hστ := h (σ.comp τ) (fun x hx => by rw [RingHom.comp_apply, hτ x hx, hσ x hx])
  apply sq.hom_ext
  · rw [hστ.2, Category.assoc, (h τ hτ).2, (h σ hσ).2]
  · rw [hστ.1, Category.assoc, (h τ hτ).1, ← Category.assoc (nudge _ _), (h σ hσ).1,
      Category.assoc, Sp.map_comp]

theorem comp {I : Type*} {l : Filter I} {σ τ : I → (R →+* R)}
    (hσ : Tendsto σ l (near R)) (hτ : Tendsto τ l (near R)) :
    ∀ᶠ i in l, nudge π ((σ i).comp (τ i)) = nudge π (σ i) ≫ nudge π (τ i) := by
  obtain ⟨s,hs,h⟩ := comp_nhd π
  have ev := hs.eventually_all.mpr (fun x _ => eventually_fix x)
  filter_upwards [hσ.eventually ev, hτ.eventually ev] with _ h₁ h₂
  exact h _ _ h₁ h₂

theorem pow :
    ∀ᶠ σ in near R, ∀ m : ℕ, nudge π (σ ^ m) = ((show End X from nudge π σ) ^ m : End X) := by
  obtain ⟨s,hs,h⟩ := comp_nhd π
  filter_upwards [hs.eventually_all.mpr (fun x _ => eventually_fix x)] with σ hσ m
  have hp (n : ℕ) (x) (hx : x ∈ s) : (σ ^ n) x = x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change σ ((σ ^ n) x) = x
      rw [ih, hσ x hx]
  induction m with
  | zero => exact id π
  | succ m ih =>
    rw [pow_succ, pow_succ']
    exact (h _ σ (hp m) hσ).trans (by rw [ih]; rfl)

end MotivicAction

end OAI.NumberTheory.Transcendence.PeriodRelations
