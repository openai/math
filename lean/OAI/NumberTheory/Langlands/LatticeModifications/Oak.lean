module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastAfter
public import OAI.NumberTheory.Langlands.LatticeModifications.FrobGauge

/-!
# Root branch over a bare clutch

At a universal clutch alone, without chains or word, it makes sense
to ask for a Lang marking. Precisely, `c` is a level-`l` iso jet from
`L` to `Y`. A key `k` is a level-`t` iso jet from the standard lattice
`Λ` to some `M` within distance `a` of `L`, satisfying

`F(k) = c k`.

Here `c` must be high enough to be shifted to `M`. Equivalently one can
lift `c` to a rational iso (using ghost coordinates) and ask that
`c(M) = F(M)` and the equation holds at level t. This has good geometric
properties for `t > 2a`, `l ≥ t + 2a`.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
  {X Y : Space k} {A B : CommAlgCat.{0} k} {a : ℕ} {t l m : ℕ∞}

namespace oak

/-- Lang condition. -/
structure Fits (σ : Equiv.Perm E) (a : ℕ)
    (c : isoJet p k n E l A) (j : isoJet p k n E t A) : Prop where
  std : (src ..).app j = latSpace.std p n E A
  bound : Within a ((src ..).app c) ((tgt ..).app j)
  room : CanShift t c ((tgt ..).app j)
  twist : (isoJet.F p k n t 1 σ).app j = castAfter j c room


variable {c : isoJet p k n E l A} {j : isoJet p k n E t A}

lemma Fits.map (h : Fits σ a c j) (φ : A ⟶ B) :
    Fits σ a ((isoJet ..).map φ c) ((isoJet ..).map φ j) where
  std := by rw [Hom.naturality,h.std,latSpace.map_std]
  bound := by
    rw [Hom.naturality,Hom.naturality]
    exact h.bound.map (latSpace.shrinkHom_map φ)
  room := by rw [Hom.naturality]; exact h.room.map φ
  twist := by rw [Hom.naturality, h.twist, map_castAfter]

variable (p k n σ a t l) in
def sub : Subsp (isoJet p k n E l ×ₛ isoJet p k n E t) where
  mem v := Fits σ a v.1 v.2
  map φ _ h := h.map φ

end oak

variable (p k n σ a t l) in
/-- The space of clutches and keys. -/
def oak : Space k := (oak.sub p k n σ a t l).space

namespace oak

variable (p k n σ a t l) in
def clutch : oak p k n σ a t l ⟶ isoJet p k n E l :=
  (sub ..).ι ≫ prod.fst
variable (p k n σ a t l) in
def key : oak p k n σ a t l ⟶ isoJet p k n E t :=
  (sub ..).ι ≫ prod.snd

lemma fits (d : oak p k n σ a t l A) :
    Fits σ a ((clutch ..).app d) ((key ..).app d) := d.property

lemma hom_ext {f g : X ⟶ oak p k n σ a t l}
    (hc : f ≫ clutch .. = g ≫ clutch ..) (hk : f ≫ key .. = g ≫ key ..) : f = g :=
  (cancel_mono (sub ..).ι).mp (prod.hom_ext hc hk)


variable (c : X ⟶ isoJet p k n E l) (j : X ⟶ isoJet p k n E t)
  (h : ∀ ⦃A⦄ (x : X A), Fits σ a (c.app x) (j.app x))
include h in
def lift : X ⟶ oak p k n σ a t l :=
  (sub ..).lift (prod.lift c j) (fun x => h x)

@[reassoc (attr := simp)] lemma lift_clutch : lift c j h ≫ clutch .. = c := rfl
@[reassoc (attr := simp)] lemma lift_key : lift c j h ≫ key .. = j := rfl

lemma twist_iff (L : latSpace p k n E A) (x b : ghostGauge p k n E A) (h₁) :
    (isoJet.F p k n t 1 σ).app (ofGauge t (latSpace.std p n E A) x⁻¹) =
      castAfter (ofGauge t (latSpace.std p n E A) x⁻¹) (ofGauge l L b) h₁ ↔
    latSpace.SameJet t (latSpace.std p n E A) x⁻¹
      (((ghostGauge.F p k n 1 σ).app x * b)⁻¹) := by
  rw [F_ofGauge, castAfter_ofGauge, latSpace.F_std, (ghostGauge.isHom_F ..).inv]
  generalize (ghostGauge.F p k n 1 σ).app x = g
  constructor
  · intro e
    simpa using latSpace.SameJet.mul e.symm (.refl _ _ b⁻¹)
  · intro e
    simpa [latSpace.SameJet] using e.symm.mul (.refl _ _ b)

end oak
end OAI.NumberTheory.Langlands.LatticeModifications
