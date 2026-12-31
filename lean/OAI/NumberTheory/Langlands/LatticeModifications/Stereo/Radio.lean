module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Shipment
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Portico

/-!
# The arithmetic radio on a positive sticker
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open scoped Ac
open Supply

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S}

open Filter _root_.Topology Anchor Almanac

variable {s : g.Shop} {I : Type} {W : I → WireSys B.N}

abbrev Radio {I : Type} (s : g.Shop) (W : I → WireSys B.N) := ∀ i, Sight s (W i)

namespace Radio

variable (z : Radio s W)

abbrev table (U : UFrame I) : Table I where
  U := U
  H i := ((z i).x.a.socket (z i).v).H
  X i := (z i).shot.tgt

abbrev Domain := ∀ i, (z i).ray
abbrev Cut := ∀ i, (z i).cut

abbrev parcels (x y : I → Sigils) : I → Shipment :=
  fun i => ⟨x i, y i, (z i).w⟩

def play (p : z.Cut) : z.Domain := fun i => (z i).speak (p i)

variable [Serre.Available.{0}] (U : UFrame I)

def speak (p : z.Cut) := (z.table U).vote (z.play p)

def ink (p : Plaque S → z.Cut) := voice (fun m => z.speak U (p m))

def Says (p : Plaque S → z.Cut) (k : Plaque S → (z.table U).Result) : Prop :=
  ∀ Ω, Heard (fun m => z.speak U (p m)) Ω (k Ω)

lemma Says.eq {p} {k} (h : z.Says U p k) : z.ink U p = k := funext fun Ω => (h Ω).voice_eq

lemma matching [U.CI] {Y Z : Type*}
    [Lattice Y] [OrderTop Y] [MetricSpace Y]
    [Lattice Z] [OrderTop Z] [MetricSpace Z]
    {f : (z.table U).Result → Z} {j : Y → Z} (h : Mic f) (k : Mic j)
    {p : Plaque S → z.Cut} {w : Plaque S → Y}
    (e : ∀ m, f (z.speak U (p m)) = j (w m))
    (y : Plaque S → Y) (a : ∀ Ω, Heard w Ω (y Ω)) :
    z.Says U p (z.ink U p) ∧ ∀ Ω, f (z.ink U p Ω) = j (y Ω) := by
  have h (Ω) := (z.table U).travels (fun m => z.play (p m)) w h k e (a Ω)
  exact ⟨fun Ω => (h Ω).1, fun Ω => (h Ω).2⟩

structure Metered (fee : I → ℝ) (m : ℝ) : Prop where
  ok : (z.table U).Ok
  on : ∀ᶠ i in U.f, (z i).On
  pos : ∀ᶠ i in U.f, 0 < fee i
  rate : Tendsto (fun i => fee i * (z i).factor) U.f (𝓝 m)

variable {z U} {fee : I → ℝ} {m : ℝ}

lemma Metered.eq (h : z.Metered U fee m) (p q : z.Cut)
    (a : Tendsto (fun i => rdist (p i) (q i) / fee i) U.f (𝓝 0)) :
    z.speak U p = z.speak U q := by
  apply ((z.table U).agrees h.ok ..).mp
  have b := a.mul h.rate
  rw [zero_mul] at b
  refine (Cost.of_tendsto b).smaller ?_
  filter_upwards [h.pos, h.on] with i hi ho
  rw [← mul_assoc, div_mul_cancel₀ _ hi.ne']
  exact ho.speak_rdist ..

end Radio

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
