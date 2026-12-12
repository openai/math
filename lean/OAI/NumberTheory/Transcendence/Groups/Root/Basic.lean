module

public import OAI.NumberTheory.Transcendence.Groups.Root.Frame
import OAI.NumberTheory.Transcendence.Groups.Root.Finite
import OAI.NumberTheory.Transcendence.Groups.Root.Reflection

/-!
# Lattice upper bound on kernels

Pass from cocharacter crossing to π₁ by coroot lifting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

variable {m : Type} [Fintype m] [DecidableEq m] {H : Subgroup (GL m ℂ)}
variable {p : H →* G} {μ ν : ℂˣ → GL n ℂ}

namespace Lifts

lemma conj (hl : Lifts p ν) (hp : Isogeny p) {g} (hg : g ∈ G) :
    Lifts p (fun t => g * ν t * g⁻¹) := by
  obtain ⟨x,hx⟩ := hp.surjective ⟨g,hg⟩
  obtain ⟨ν',hr,hν⟩ := hl
  refine ⟨(MulAut.conj x).toMonoidHom.comp ν',(regular_mulAut_conj _).comp hr,fun t => ?_⟩
  change (p (x * ν' t * x⁻¹)).val = g * ν t * g⁻¹
  rw [map_mul,map_mul,map_inv,hx, ← hν]
  rfl

lemma twisted (hl : Lifts p ν) (hq : DefinedOver ℚ (SetLike.coe H))
    (hr : RationalOn ℚ (fun g => (p g).val)) (σ : GalC) :
    Lifts p (Root.twisted σ ν) := by
  obtain ⟨ν',hreg,hν⟩ := hl
  have h := (IsCochar.of_cod ν' hreg).twisted hq σ
  refine ⟨_,h.regular_restrict,fun t => ?_⟩
  rw [Root.twisted, ← hν]
  exact (hr σ (.rat σ) _ _ _).symm

end Lifts

namespace Frame

variable [TorusTheory] (F : Frame G)

lemma crossing (hp : Isogeny p) :
    ∃ f : F.PiOne →+ Additive p.ker, Surjective f ∧
      ∀ ν a, F.IsClass ν a → (f a = 0 ↔ Lifts p ν) := by
  obtain ⟨g,hs,he⟩ := TorusTheory.crossing hp.closed hp.connected _
    hp.regular hp.surjective hp.finite F.torus_max
  let g' := MonoidHom.toAdditiveRight g
  have h0 : corootLattice F.L F.T ≤ g'.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨χ,hx⟩
    obtain ⟨e,y,he',hy,ht⟩ := hx.triple
    exact (he x).mpr
      (TorusTheory.lift_sl2 F.closed hp.closed hp.connected _ hp.regular hp.surjective hp.finite
        F.torus_max (incl x).prop (lieOf_mono F.levi.le he'.mem) (lieOf_mono F.levi.le hy.mem) ht)
  let f := QuotientAddGroup.lift _ _ h0
  refine ⟨f,fun a => ?_,?_⟩
  · obtain ⟨x,hx⟩ := hs a.toMul
    exact ⟨F.mkClass x.toAdd,congrArg Additive.ofMul hx⟩
  rintro ν _ ⟨hν,a,ha,hmem,x,hx,rfl⟩
  let ν₀ := fun t => a * ν t * a⁻¹
  have hle : Lifts p ν ↔ Lifts p ν₀ :=
    ⟨fun h => h.conj hp ha,fun h => by simpa [ν₀, mul_assoc] using h.conj hp (inv_mem ha)⟩
  change g (.ofAdd x) = 1 ↔ _
  rw [he,hx,hle]
  constructor
  · rintro ⟨τ,hr,hd⟩
    exact ⟨τ,hr,congrFun
      ((IsCochar.of_cod (p.comp τ) (hp.regular.comp hr)).eq_of_deriv (hν.conj ha) hd)⟩
  · rintro ⟨τ,hr,hτ⟩
    exact ⟨τ,hr, congrArg cocharDeriv (funext hτ)⟩

lemma crossing_d (hp : Isogeny p) (hl : ∀ σ, Lifts p (twisted σ μ)) :
    ∃ f : F.Bound μ →+ Additive p.ker, Surjective f ∧
      ∀ ν a, F.IsClass ν a → (f (QuotientAddGroup.mk a) = 0 ↔ Lifts p ν) := by
  obtain ⟨g,hs,he⟩ := F.crossing hp
  have h : F.dGroup μ ≤ g.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨σ,hσ⟩
    exact (he _ _ hσ).mpr (hl σ)
  refine ⟨QuotientAddGroup.lift _ _ h,fun a => ?_, he⟩
  obtain ⟨x,hx⟩ := hs a
  exact ⟨QuotientAddGroup.mk x,hx⟩

lemma basic : F.Basic where
  recognition := F.base.recognition
  torus_max := F.torus_max
  exists_class := F.exists_class
  descent h := F.descent h
  finite := F.finite_bound
  kernel _ _ _ _ _ _ hp hq hr hl := by
    obtain ⟨f,hs,-⟩ := F.crossing_d hp (hl.twisted hq hr)
    exact ⟨AddMonoidHom.toMultiplicativeLeft f, hs⟩

end Frame

theorem RootBasics.assemblyStep [TorusTheory] : RootBasics where
  frame := Frame.nonempty
  basic := Frame.basic

end OAI.NumberTheory.Transcendence.Groups.Root
