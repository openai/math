module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-! Brightness for beacon deployments; allows moving actual outposts. -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Terrain Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]

abbrev Outpost.flautist (o : Outpost B) : Vocalist B.rates o.p o.C :=
  ⟨o.tuner,o.geo,o.choir,o.rep,o.vocal⟩

namespace Point.Beacon

open CategoryTheory.Langlands

variable {I : Type} (o : Beacon B I) (l : S.Scope o.p)

/-- Fill using a passive word on a given lot. No anchor condition. -/
def Feathers : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {U : UFrame I} {T : I → Terrain l y} {t z A},
  let c := cap o T t z A
  let r := land T t z
  r.Valid U A → ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < 1 →
    ∃ K > (0 : ℝ), ∀ᶠ i in U.f,
      ∀ P : r.poses A i, P.Tier n →
        ∃ s : Finset (r.poses A i),
          let e := B.surcharge A (z i)
          (∀ Q ∈ s, Q.pair = P.pair ∧ r.Allows A n i Q) ∧
          s.card * c.mass i ≤ K * e ∧
          ∀ H : ℝ, 0 < H →
            (1-ε)*e*H ≤ rk (s.sup fun Q => genRed H (c.cut i Q))

variable [Serre.Available.{0}]

structure Bright (D : Daylight S) : Prop where
  feathers : o.Feathers l
  valid {y : ℕ → S.QuakeShape} {U : UFrame I} {T : I → Terrain l y} {t z A}
    [U.CI] :
    (land T t z).Valid U A → (cap o T t z A).Valid U
  roof {y : ℕ → S.QuakeShape} {U : UFrame I} {T : I → Terrain l y} {t z A k}
    {f : Fleck (fun i => (T i).venue) k} {x} {v : Viewport U} [U.CI]
    (h : (land T t z).Valid U A) :
    (y k).Ordinary → A.slots = {k} →
    S.clock.Native o.p ((y k).order false) f.blot.w → f.FirstLight U x →
    v.Macro → (lease o T t z A f).Roof (valid h) v
  shallow {y : ℕ → S.QuakeShape} {U : UFrame I} {T : I → Terrain l y} {t z A k}
    {f : Fleck (fun i => (T i).venue) k} {a j} [U.CI]
    (m : D.Morn U T t z A f a) :
    Fits A.face t → j ∈ Set.Ioo 0 a →
    ∃ (v : Viewport U), v.width = 1 ∧ ∃ d > 0,
      (lease o T t z A f).Paid (valid m.valid) v d j
  projects (i : I) : Transverse.Strong (o.out i).sys.mass

lemma bright_const_iff {o : Outpost B} {l : S.Scope o.p} {D : Daylight S} :
    (∀ I, (const I o).Bright l D) ↔ o.Bright l D :=
  ⟨fun h =>
    { feathers := (@fun _ I _ => (h I).feathers)
      valid := (@fun _ I _ => (h I).valid)
      roof := (@fun _ I _ => (h I).roof)
      shallow := (@fun _ I _ => (h I).shallow)
      projects := (h Unit).projects () },
   fun h _ => ⟨h.feathers,h.valid,h.roof,h.shallow,fun _ => h.projects⟩⟩

end Point.Beacon
end OAI.NumberTheory.Langlands.LatticeModifications
