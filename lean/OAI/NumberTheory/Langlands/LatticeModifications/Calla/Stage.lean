module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Plant.Bloom
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim.Peel

/-!
# One mission with no lag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply _root_.Filter

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {W : WireSys B.N} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

open _root_.Topology WireSys Notary

/-- No lag. The shadow relation is definitionally equality of the family with
the constant image. -/
abbrev stage (turn : W.Emb o.sys) (t : Terrain l y) : Mission W o l y :=
  ⟨Unit, ⟨pure ()⟩, fun _ => t, Junction.strictly (fun _ => turn)⟩

lemma stage_valid (turn : W.Emb o.sys) (t : Terrain l y) : (stage turn t).Valid := by
  refine ⟨Junction.strictly_raw ..,?_⟩
  intro X p x y hx lim
  have eq : x = y := by
    funext i
    cases i
    have also : Tendsto (fun i => dist (x i) (y i)) (stage turn t).U.f
        (𝓝 (dist (x ()) (y ()))) := tendsto_const_nhds
    exact dist_eq_zero.mp (tendsto_nhds_unique also lim)
  exact eq ▸ hx

namespace Plant

abbrev claim (p : Plant o l W y) (I : Type) (a : ℝ) :
    Claim S (fun _ : I => W) where
  o := o
  l := l
  y := y
  run := fun _ => stage p.turn p.t
  limit := p.t
  j := p.j
  fleck := p.fleck _
  u := a

variable {p : Plant o l W y} {D : Daylight S} {a : ℝ} {A : Badges} {z : I → Badge → ℕ}

lemma Valid.glow (v : p.Valid) (on : Terrain.On U p.f A z) (ne : A.Nonempty)
    (mild : ∀ b ∈ A, b.exp < 1) (pos : 0 < a) (live : p.Live D a A) :
    (p.claim I a).Glow D U z A := by
  refine ⟨Eventually.of_forall fun _ => stage_valid .., on.flight, ?_, v.fits.mono on.face⟩
  let r := (p.claim I a).run
  have on' : Terrain.On (r.during U) p.f A (r.zoom z) :=
    ⟨on.face,on.flight.reindex (r.down U)⟩
  obtain ⟨_,h,g⟩ := v.morn on' ne mild live
  exact ⟨_,g,pos,h⟩

variable [VelocityKit.{0}]

lemma stage_wax (p : Plant o l W y) (a : ℝ) (w : Sigils) :
    (stage p.turn p.t).wax p.blot (fun _ => some p.pose) a w = p.wax a w := by
  let m := stage p.turn p.t
  funext n k
  have rel : m.lift k = fun _ => p.turn.app k :=
    (stage_valid p.turn p.t).lift_rel k
  change (∀ᶠ i in m.U.f, Terrain.wax o p.t p.blot (some p.pose) a w n (m.lift k i)) = _
  rw [rel]
  exact propext eventually_const

lemma bloom_iff_melt : p.Bloom a U A z ↔ (p.claim I a).Melt U z A := by
  simp only [Bloom, ← stage_wax]
  rfl

end Plant
end OAI.NumberTheory.Langlands.LatticeModifications.Calla
