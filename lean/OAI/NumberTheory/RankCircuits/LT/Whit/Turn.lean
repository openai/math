module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Act
public import OAI.NumberTheory.RankCircuits.LT.Finite.Natural

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

open Amp
namespace Singer

lemma knob_auto (h : Knob) {v w : Spot K none} (σ : K →+* K) (e : w.under σ = v) :
    (h.ade v).push (Ade.mapG σ) = h.ade w := by
  rw [Knob.ade, push_push _ v.place.continuous_postG (Ade.continuous_mapG _),
    Knob.ade, ← h.push_loc v w (Spot.continuous_map σ e) (Spot.deg_endo σ e),
    push_push _ (Spot.continuous_mapG _ _) w.place.continuous_postG]
  simp only [Spot.mapG_post_endo σ e]

lemma turn_act (cf : Continuous f) (σ : K →+* K) (A : Amp (GL2 (Ade K))) :
    A.act (f ∘ Ade.mapG σ) = ((A.push (Ade.mapG σ)).act f) ∘ Ade.mapG σ := by
  funext x
  simp only [Amp.act, Function.comp_apply, map_mul]
  rw [push_apply _ (Ade.continuous_mapG _) (by fun_prop)]

lemma promote (σ : K →+* K) : ∃ e : K ≃+* K, e.toRingHom = σ := by
  have : Function.Surjective σ := (LinearMap.injective_iff_surjective
    (f := ((σ.toRatAlgHom).toLinearMap))).mp σ.injective
  exact ⟨RingEquiv.ofBijective _ ⟨σ.injective, this⟩, rfl⟩

lemma turn (hf : Singer S 1 t f) (σ : K →+* K) (t' : Tones K)
    (eq : ∀ p ∈ S, ∀ w, t p w = t' p (w.under σ)) :
    Singer S 1 t' (f ∘ Ade.mapG σ) where
  continuous := hf.continuous.comp (Ade.continuous_mapG σ)
  bounded := hf.bounded.imp (fun _ h x => h _)
  rational g x := by
    change f (Ade.mapG σ (Ade.diagG g * x)) = _
    rw [map_mul, Ade.mapG_diagG]
    exact hf.rational ..
  center z x := by
    change f (GL2.map _ _) = _
    rw [map_mul, map_scalar, hf.center]; rfl
  knob v h := by
    obtain ⟨w, e⟩ := Spot.under_surjective σ v
    rw [turn_act hf.continuous, knob_auto h σ e, hf.knob]
  sph p hp v := by
    obtain ⟨w, e⟩ := Spot.under_surjective σ v
    rw [turn_act hf.continuous, Spot.eK_auto σ e, hf.sph p hp]
  tone p hp v := by
    obtain ⟨w, e⟩ := Spot.under_surjective σ v
    rw [turn_act hf.continuous, Spot.T_auto σ e, hf.tone p hp, eq p hp, e]; rfl
  cusp := by
    obtain ⟨e, rfl⟩ := promote σ
    intro g
    let x := Ade.mapG e.toRingHom g
    convert! (holoMean_map (hf.continuous.comp (by fun_prop)) (hf.root.periodic x) e).trans (hf.cusp x)
      using 2
    funext y
    change f (GL2.map _ _) = _
    rw [map_mul, map_upper]
    rfl

lemma turn_voice (hf : Singer S ω t f) (σ : K →+* K) :
    voice (f ∘ Ade.mapG σ) 1 = voice f 1 := by
  obtain ⟨e, rfl⟩ := promote σ
  have := hf.continuous
  unfold voice
  rw [← holoMean_map (by fun_prop) (hf.root.wrap 1) e]
  congr 1; funext x
  change Ade.ψ _ * f (GL2.map _ _) = _
  rw [mul_one, map_upper, mul_one, ← map_neg, Ade.ψ_iso]

lemma conjugate (occ : Occurs S 1 t) (σ : K →+* K) :
    Occurs S 1 (fun p v => t p (v.under σ)) := by
  obtain ⟨e, rfl⟩ := promote σ
  obtain ⟨f, hf, n⟩ := occ
  refine ⟨_, hf.turn e.symm.toRingHom _ (fun p _ w => ?_), ?_⟩
  · rw [← Spot.under_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id K by ext; simp, Spot.under_id]
  · intro h
    apply n; funext x
    have inv (a) : Ade.map e.symm.toRingHom (Ade.map e.toRingHom a) = a := by
      ext; simp; congr 1; ext; simp
    have : Ade.mapG e.symm.toRingHom (Ade.mapG e.toRingHom x) = x := by
      apply GL2.ext <;> exact inv _
    simpa only [Function.comp_apply, this, Pi.zero_apply] using congrFun h (Ade.mapG e.toRingHom x)
