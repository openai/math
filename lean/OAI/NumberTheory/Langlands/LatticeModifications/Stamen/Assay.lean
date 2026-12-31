module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sweet.Mellow
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Align

/-! Uniform assay of coupons on the summer actor -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen

open PIT Supply Sweep Cache Stand DG Emission Years Fanfare _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {p : x.Buttons} {s : ℕ → ℕ}


private lemma intake [Shuttle.TicketLaw] (g : h.ValidAt p s) :
    Nonempty (Intake h) := by
  obtain ⟨i⟩ := g.gx.choose_spec.gift.read
  exact ⟨fun v => Graph.Rep.isoAt i (Shuttle.index v),
    fun {v w} => @i.hom.naturality (Shuttle.index v) (Shuttle.index w)⟩

abbrev plant (v : h.seed) : h.billX.seeds.Obj := (Shuttle.index v, 0)

lemma plant_surjective : Function.Surjective (plant (h := h)) := by
  rintro ⟨⟨w,hw⟩,a⟩
  obtain rfl : a = 0 := Subsingleton.elim ..
  exact ⟨⟨w,hw⟩,rfl⟩


variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M} {q : h.tY.Packet}

abbrev ticket (t : Trolley h M) (q : h.tY.Packet) (v : h.seed) (i : h.tX.Packet)
    (mask : M) :=
  (due h.ex U m t.recipe t.Ω (t.label v i q) (t.joint v i q)).cash mask

variable [SummerLaw] {sw : h.ex.Sweet U F m}

lemma assay [Shuttle.TicketLaw] [DrumLaw]
    (g : h.ValidAt p s)
    (V : t.Voucher t.hull) (run : t.Realizes t.rack) (hq : t.HotY q)
    (hy : Fits U (x.lamp m) (t.wy q))
    {c : sw.Cue} (play : c.Plays)
    (b : Bulb (wick sw.heat hy)) (mask : M) (δ : ℝ) :
    ∃ j : (sw.actor .direct).actor (wick sw.heat hy) ≅ (t.rack.T q).src,
      ∀ v i, t.HotX v i →
        let a := gen h.billX.studio F.cone .direct (plant v)
        h.billX.roll.live (plant v) i ∧
        Clear (sw.gauge .direct) ((t.rack.T q).tgt.ob a) i ∧
        ∀ n, Warm (h := sw.heat) sw.watts b δ n (Trolley.wx (x := x) h v i)
          (Mor.ker (ticket (x := x) t q v i mask)) →
          Pierces (c.mod i) b (hook j ((t.rack.T q).cash mask) a) δ (n.app _).range := by
  obtain ⟨l⟩ := intake g
  obtain ⟨e⟩ := run.T q hq
  have tight : Tight t q := (wick sw.heat hy).property
  obtain ⟨j,blend⟩ := DrumLaw.blend g run (sw.lights .direct) hq V tight c play l (Row.srcIso e)
  refine ⟨j.symm,fun v i hi => ?_⟩
  intro a
  let lease := V.X v q hq
  obtain ⟨live,clear,heat⟩ := Sweet.mellow (s := sw) (c := c) (Y := t.wy q) hy (plant v) i play t.recipe t.Ω mask
    (t.label v i q) ((t.hull.T q).eval _) lease.iso.hom (lease.earns i hi)
    (z := (t.rack.T q).tgt.ob a)
    (hook (e := sw.actor .direct) (y := wick sw.heat hy) j.symm ((t.rack.T q).cash mask) a)
    (align e mask j (h.run.obj v) (l.iso v) (c.sit _ (wick sw.heat hy)).hom lease.iso.hom (blend v))
  exact ⟨live,clear,fun n => heat n b δ⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
