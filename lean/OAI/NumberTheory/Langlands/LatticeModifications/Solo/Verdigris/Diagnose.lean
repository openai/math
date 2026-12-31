module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Criterion

/-!
# Applying the assay law to the appointment

-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris

open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {I : Type} {U : UFrame I}

open ArithmeticShtukas Choreo Pair.Illum Stay

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
variable {P : Stay W} {J : Balcony P}
variable {d : Deck U} {m : entries P.seat I} {n : entries J.seat I}
variable {C : Coat P.seat J.seat}
variable {a : S.QuakeShape} {t : Terrain P.l fun _ => a} {θ : Tune P.l a} {j : ℚ}
  {D : Daylight S} {r : (J.stay.role d (matchTo m n)).sheets}

omit [VelocityKit] [Serre.Available] in
theorem tender_pearl (P : Stay W) (m : entries P.seat I)
    {g : Face} (z : Pearl P.playing U m g) :
    Tender U P.seat m z.toBuoy g 1 := by
  refine ⟨z.valid.focal, ?_⟩
  rw [z.marked]
  exact z.wave.mass.congr fun i => congrArg (· * _)
    (PIT.weight_word (P.playing.press m) z.bag (fun j => P.seat.year.wires (z.aux j)) i)

theorem Couple.testify (p : Couple J C t θ j D d m n r) (law : AssayLaw W D)
    (h : P.Spun θ U m)
    (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy)
    (Ω) (high : (θ.high j).Wide (x.fare + y.fare)) :
    Testimony J C t θ j d m n r h x y Ω := by
  let z := gem h x y
  have a : Tender U P.seat m z.toBuoy θ.pair.face 1 := tender_pearl P m z
  have b := a.cross p.scene.vi.toFits p.rank p.ref_scene.vi.toFits p.booking.rank
  exact ⟨⟨_, mul_pos zero_lt_one (pow_pos (div_pos (J.stay.pulp t).vol_pos
    (P.pulp t).vol_pos) _), b⟩, law p.lit p.scene.vi.toFits p.rank h.xy p.ref_scene
      p.booking a high Ω⟩

theorem Toll.cofi (p : Couple J C t θ j D d m n r) (law : AssayLaw W D)
    {h : P.Spun θ U m} {Z} (test : Toll J C θ j d m n r h Z) : P.Cofi t θ j U m Z := by
  intro _ Ω a q low
  obtain ⟨x, y, ⟨b, ok, step⟩, lt⟩ := test Ω a q low
  have t := p.testify law h x y Ω (low.mono lt.le (lace h x y).white.supports)
  exact ⟨x, y, ((t.sealed_iff b).mp ok).receipt step, lt⟩

private theorem complete {Z s} (bond : P.Bond t θ j U d m s Z)
    (v : P.Vouches t θ j U d m s Z)
    (punch : Punch (f := P.playing) θ.pair U m s (θ.high j).Wide)
    (h : P.Spun θ U m)
    (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy)
    (high : (θ.high j).Wide (x.fare + y.fare)) {Ω} (a : Z.Allows Ω)
    (test : Testimony J C t θ j d m n r h x y Ω)
    (sync : ∃ b, (P.playing.see U).sub b =
      (x.slate.fuse y.slate).pull (s.k (x.fare + y.fare) _ Ω)) :
    Pays J C θ d m n r h x y Ω ∧
    ∀ b, Sealed J C θ d m n r h x y Ω b ↔
      x.slate.crop y.slate (s.k (x.fare + y.fare) _ Ω) = b := by
  obtain ⟨b, e⟩ := sync
  have ok := (v.stencil_iff (h := h) bond high Ω b).mpr e
  refine ⟨⟨b, (test.sealed_iff b).mpr (a ▸ ok), punch x y high (lace h x y) Ω b e⟩, ?_⟩
  intro k
  rw [test.sealed_iff]
  constructor
  · intro s
    exact Stencil.echo v bond high (a.symm ▸ s)
  · intro val
    subst k
    rw [Stencil.echo v bond high ok]
    exact a ▸ ok

theorem Couple.diagnose (p : Couple J C t θ j D d m n r)
    (pr : Procurement W D) (law : AssayLaw W D) (mast : Mast W D)
    (vouch : ∀ {Z s}, P.Bond t θ j U d m s Z → P.Vouches t θ j U d m s Z)
    (sync : ∀ {Z s}, P.Bond t θ j U d m s Z →
      ∀ (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy),
        (θ.high j).Wide (x.fare + y.fare) →
          ∀ Ω, ∃ b, (P.playing.see U).sub b =
            (x.slate.fuse y.slate).pull (s.k (x.fare + y.fare) _ Ω)) :
    Diagnosis J C t θ j d m n r := by
  let := p.booking.ci
  obtain ⟨_, _, e⟩ := pr.mirror p.scene p.rank
  have h : P.Spun θ U m := e.ready
  refine ⟨h, p.testify law h, ?_, ?_⟩
  · intro Z
    refine ⟨Toll.cofi p law, ?_⟩
    intro c Ω a q low
    obtain ⟨s, b, u⟩ := (mast.cofi_iff p.scene p.seat p.rank).mp c
    obtain ⟨x, y, -, lt⟩ := c h Ω a q low
    have high : (θ.high j).Wide (x.fare + y.fare) :=
      low.mono lt.le (lace h x y).white.supports
    exact ⟨x, y, (complete b (vouch b) u h x y high a (p.testify law h x y Ω high)
      (sync b x y high Ω)).1, lt⟩
  · intro Z s b u x y high Ω a
    exact complete b (vouch b) u h x y high a (p.testify law h x y Ω high)
      (sync b x y high Ω)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris
