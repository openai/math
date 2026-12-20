/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Remote.Hertz

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096
namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive}
open Shore
variable {F : Cab z} {s : Slot} {p : HPrime} {q r : HParam}

variable {e : ℕˢ}

local notation "emb" => z.main.engrave s p e
local notation "Ω" => z.main.G
local notation "Y" => emb (F.lamp s q)


structure Sonar (F : Cab z) (s : Slot) (p : HPrime) (e : ℕˢ) (q : HParam) : Prop
    extends F.Radar s p q where
  post : Hold z s p e
  inside_le : e ≤ inside.deep

namespace Sonar
variable (h : F.Sonar s p e q)

include h
abbrev ear := h.post.deck

lemma skid : Skid ((Ω).res (Q 1600)) h.ear.helm (h.ear.gun F.torch) Y :=
  h.post.skid F h.ns

lemma stable : Station.SheetStable pin (F.lamp s q) :=
  F.lamp_stable (by trop only [h.good]) h.ns

lemma stable_smul {f : (z.main.X s).Aut} (hf : Neat f) :
    Station.SheetStable pin (f • F.lamp s q) :=
  h.stable.move (by trop only [h.good]) (by trop only) hf


variable {X Z : (z.main.X s).Flag}
local notation "deep" => z.main.engrave s p inside.deep


lemma inward (hx : Station.SheetStable pin X) (hz : Station.SheetStable pin Z) :
    (emb X).nd (emb Z) ≤ₐ[2] (deep X).nd (deep Z) := by
  have d := (h.hold .inside).vaulted
  have k := h.post.vaulted
  have i := (k.toward hx hz d h.inside_le).nd (k.toward hz hx d h.inside_le)
  rw [show (1:(Ω).R).sqrt = 1 from by cash [(1:(Ω).R).sqrt_props],one_mul] at i
  trop only [i]


variable {k : ℤˢ}

lemma echo_vault (g : F.Sonar s p e r) {a b : Param} (hq : Near q a) (hr : Near r b)
    {x : ℝ} (div : (p.nat:ℤˢ) ∣ k) (hk : HasSt (phase s.a k) x) :
    (emb (F.torch.gun s (iconst _ k) • F.lamp s q)).nd (emb (F.lamp s r))
      ≤ₐ[2] (Ω).ofReal (echo z a b x) :=
  (h.inward (h.stable_smul (Neat.gun ..)) g.stable).trans
    (h.echo_return g.toRadar hq hr div hk)


local notation "G" => h.ear.gun F.torch
local notation "span" => shearBase * hsqrt s.a

lemma quiet (d : (p.nat:ℤˢ) ∣ k) (n : (k:ℝˢ) ≺ span) :
    Mist 2 (G (iconst _ k) • Y) Y := by
  have m : (k:ℝˢ) ≼ₐ[pasFuel] shearBase := by trop only [h.good,n]
  have e0 : std (0:ℝ) = 0 := by standardize; rfl
  have i : HasSt (phase s.a k) 0 := by
    unfold phase; trop only [n,e0]

  obtain ⟨a,u⟩ := h.ns
  have v := h.echo_vault h u u d i
  rw [echo_zero,(Caravan.gun F.torch (.const m)).engrave h.post.landing] at v
  rtrop only [v,e0]

lemma quiet_many {k : Steps z} (d : ∀ i, (p.nat:ℤˢ) ∣ k i)
    (n : ∀ i, (k i:ℝˢ) ≺ span) :
    Mist 2 (G k • Y) Y := by
  have s := h.skid
  have m : LoadsRaw k := by intro i; trop only [n i,h.good]
  exact (s.ramp.smul (s.tuned.route m)).mist s.ramp (by trop) fun i =>
    h.quiet (d i) (n i)
