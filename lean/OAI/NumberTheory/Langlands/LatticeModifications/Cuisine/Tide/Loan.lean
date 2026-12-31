module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CropActive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Deal

/-!
# Moving from mirror to source

For each mask within the patch we have a horizontal cut on every
valid positive sticker, painting the mirror cut. In applications this
will be by squeeze (starting on cofinal widths).
No compatibility between masks is assumed.
First crop to the patch at target. Choosing paintings gives the inlay
for initiating the usual Tide movement.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Stereo Emission Projector
open scoped Ac

variable [Serre.Available.{0}]
  {K : Ac.{0}} [Tensor K] {I J : Type}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {C : Worth.Patch S}

section

variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
  {P : Projector x y b} {h : P.Plugged}

def Swatch (h : P.Plugged) (W : Qty → Prop)
    (s : Recipe y.U y.v.lamp (Worth.Mask S)) (Ω : Worth.Mask S) : Prop :=
  ∀ (t : Buoy I K) (w : t.Valid x), W t.fare →
    ∃ k, ∀ u : P.Band,
      Paints h.flash.left (Flash.right b y.H) (((t.strip u).place h).total w.holds)
        k (s.k t.fare ((t.reindex b.base).batch y) Ω)

private lemma thread {W} {s : Recipe y.U y.v.lamp (Worth.Mask S)}
    (paint : ∀ Ω, C.Allows Ω → Swatch h W s Ω) :
    ∃ i j, Sails h W i j ∧ Backs W j (s.crop C) := by
  have use := fun Ω => paint _ (C.allows Ω)
  unfold Swatch at use
  choose! k hk using use
  exact ⟨⟨fun t Ω => k Ω t⟩, ⟨fun t => (s.crop C).k t.fare (t.batch y)⟩,
    fun u t w ok _ Ω => hk Ω t w ok u, fun _ _ _ _ => rfl⟩

end

variable {T : Theme I} {x : Years K T} {U : UFrame I} {m : T.Records}
  {T' : Theme J} {y : Years K T'} {V : UFrame J} [V.CI] {n : T'.Records}
  {t : Twin} {σ : Strait t}
  {b : U.Branch V}
  {P : Projector (x.harbor U t.face m) (y.harbor V t.face n) b} {h : P.Plugged}
  {s : Recipe V (y.lamp n) (Worth.Mask S)}

theorem Deal.localize
    (d : Deal t (Feed.lens h (Worth.Mask S)) 1)
    (solid : σ.Sound)
    (active : Active σ n s)
    (go : Async (n.station V t.face) t s σ.Wide)
    {fee} (good : Recipe.Good (n.station V t.face) s σ.Wide fee)
    (paint : ∀ Ω, C.Allows Ω → Swatch h σ.Wide s Ω) :
    ∃ r : Recipe U (x.lamp m) (Worth.Mask S),
      Active σ m r ∧
      Async (m.station U t.face) t r σ.Wide ∧
      Recipe.Good (m.station U t.face) r σ.Wide (fun w Ω => fee w (C.crop Ω)) ∧
      Cross h σ.Wide r (s.crop C) := by
  have a := active.crop C
  obtain ⟨i, j, ij, back⟩ := thread paint
  obtain ⟨r,l,_,c,u,_⟩ := d.pull a.live back ij (fun _ w => w.1)
  have g : Async (m.station U t.face) t r σ.Wide := u _ (Switch.crop C go)

  refine ⟨r, ⟨l, ?_, Async.switching g⟩, g, ?_, c⟩
  · exact (d.keep solid l (Async.switching g) a.live a.switching c).mpr a.kept
  · exact (d.good c l a.live (fun _ _ _ => (one_mul _).symm)).mpr (good.crop C)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
