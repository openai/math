module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Census
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Thins.Attain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.World
import OAI.NumberTheory.Langlands.ComponentArtin
import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Post

/-!
# Census, assuming arithmetic and thinning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Langlands

open Sites Shape Langlands.GalCompact

variable {k : Type} [Field k] {C : Canvas k} [GalCompact C.K]
  {S : Cof} {X : Type} {F : Type} [Field F] [NumberField F]
  {σ : Sheeting (C.Band (right S)) X} {τ : Sheeting (AbsGal ℚ) X}

private theorem detects (r : C.Services σ τ)
    {x} {ι : ClosureHom ℚ F} (t : RepresentsField τ x ι) :
    C.Has (KF C.K ι) (right S) := by
  intro y hy
  apply (mem_KF ..).mpr
  rw [← t.2, ← r, show C.pi (right S) y = 1 from hy, map_one, Shuffle.one_apply]

private theorem transitive (r : C.Services σ τ)
    (t : SheetTransitive σ) : SheetTransitive τ := by
  refine ⟨t.1, fun x y => ?_⟩
  obtain ⟨g,e⟩ := t.2 x y
  obtain ⟨z,rfl⟩ := C.onto _ g
  exact ⟨gal C.K z, by rwa [← r]⟩

private theorem model_iso (r : C.Services σ τ)
    {x} {ι : ClosureHom ℚ F} (t : RepresentsField τ x ι)
    (ts : SheetTransitive σ) (p : C.Has (KF C.K ι) (right S)) :
    ∃ e : Leaves (KF C.K ι) ≃ X, SheetEquivariance p.sheets σ e := by
  let f (k) := σ (C.pi (right S) k) x
  have e (a b : C.K) : a⁻¹ * b ∈ KF C.K ι ↔ f a = f b := by
    rw [mem_KF, ← t.2, ← r, map_mul, map_mul, map_inv, map_inv, Shuffle.mul_apply]
    constructor
    · intro h
      have v := congrArg (σ (C.pi (right S) a)) h
      simpa using v.symm
    · intro h
      unfold f at h
      rw [← h, Shuffle.inv_apply_apply]
  let q : Leaves (KF C.K ι) → X :=
    Quotient.lift f (fun a b h => (e a b).mp (QuotientGroup.leftRel_apply.mp h))
  have bij : Function.Bijective q := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ h
      exact QuotientGroup.eq.mpr ((e a b).mpr h)
    · intro y
      obtain ⟨g,h⟩ := ts.2 x y
      obtain ⟨z,rfl⟩ := C.onto _ g
      exact ⟨z,h⟩
  refine ⟨Equiv.ofBijective q bij, ?_⟩
  rintro g ⟨a⟩
  obtain ⟨z,rfl⟩ := C.onto _ g
  rw [Has.sheets_pi]
  change σ (C.pi (right S) (z * a)) x = _
  rw [map_mul, map_mul, Shuffle.mul_apply]
  rfl

private theorem pointed (τ : Sheeting (AbsGal ℚ) X) (x : X)
    (t : SheetTransitive τ) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : ClosureHom ℚ E),
      RepresentsField τ x ι := by
  let U : OpenSubgroup (AbsGal ℚ) := ⟨Sheeting.stab τ x,
    (isOpen_discrete {g : Shuffle X | g x = x}).preimage τ.continuous⟩
  obtain ⟨E,_,ι,fin,e⟩ := ClosureHom.exists_range U
  have : NumberField E := by
    let := ι.base.toAlgebra
    have : Module.Finite ℚ E := fin
    exact NumberField.of_module_finite ℚ _
  exact ⟨E,_,this,ι,t,fun g => show g ∈ U.toSubgroup ↔ g ∈ ι.range from by rw [e]⟩

variable [ComponentArtin C.K]

private theorem service (σ : Sheeting (C.Band (right S)) X) :
    ∃! τ, C.Services σ τ := by
  let ρ := σ.comp (C.proj S)
  refine ⟨ρ.descendGal, fun x => (ρ.descendGal_gal x).symm, fun τ h => ?_⟩
  apply ContinuousMonoidHom.ext
  intro g
  obtain ⟨x,rfl⟩ := gal_surjective C.K g
  exact (h x).symm.trans (ρ.descendGal_gal x).symm

theorem census [Stabilizers C.K] (w : C.World) (h : C.Thins) : C.Census where
  read := service
  complete τ := h.descend (τ.comp (gal C.K))
  arrows {S} _ _ _ _ _ _ _ _ _ r r' := by
    constructor
    · intro h g x
      obtain ⟨z,rfl⟩ := C.onto (right S) g
      rw [r,r']
      exact h _ x
    · intro h g x
      obtain ⟨z,rfl⟩ := gal_surjective C.K g
      rw [← r, ← r']
      exact h _ x
  change {S T} _ _ d σ _ r x := by
    change σ (C.send d (C.pi (right S) x)) = _
    rw [send_pi, r]
  occurs ι S := (w.has_iff _ _).trans
    (forall₂_congr fun _ _ => Post.good_iff (KF.index C.K ι))
  model ι _ p _ r := by
    refine ⟨transitive r p.transitive, fun g => ?_⟩
    obtain ⟨z,rfl⟩ := gal_surjective C.K g
    rw [← r, Has.sheets_pi]
    exact (fixes_leaf (KF C.K ι) z).trans (mem_KF ..)
  detects r _ _ _ _ _ t := detects r t
  connected σ h := by
    obtain ⟨τ,r,_⟩ := service σ
    obtain ⟨x⟩ := h.1
    obtain ⟨E,_,_,ι,t⟩ := pointed τ x (transitive r h)
    have p := detects r t
    exact ⟨E,_,inferInstance,ι,p,model_iso r t h p⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
