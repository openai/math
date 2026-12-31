module

public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.LatticeModifications.Spectrum
import OAI.NumberTheory.Langlands.PaidSolveAnnual
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice

/-!
# Reader equations through division

At a fixed yaw with non-decreasing year-width, apply squeezing to
the quotient of a difference (given bare parameter congruence). The
quotient need not be guarded: for this step we work with the office
lease. Thus on lit sheets the difference sends the large cut into the
small one. If the original arrows are guarded, the kiosk can read
the difference and kills it.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac

variable {I D ι : Type} {M : Machine I}
variable {H : I → Heart}

@[expose] public def Reader.Permeates (r : Reader M D) (e : Edict M D ι)
    (eyes : ∀ i, (M.bench i).Eye (H i)) : Prop :=
  ∀ {p q}, Lit e.st e.head p → Lit e.st e.head q →
    (∀ᶠ i in e.st.U.f, p.tag.year i ≤ q.tag.year i) → p.tag.yaw = q.tag.yaw →
    ∀ {f g : MX M p.box q.box},
      e.guard.OK e.st.U f → e.guard.OK e.st.U g →
      (∀ᶠ i in e.st.U.f, ∀ j, (eyes i).Blur (f.val i j) (g.val i j)) →
      r.map p q f = r.map p q g

variable [Serre.Available.{0}]
variable {s : Station I}

lemma Viewer.division_air (v : Viewer M) {a b} {f g : MX M a b}
    (e : ∀ᶠ i in s.U.f, v.map f i = v.map g i ≫ₐ (v.lamp i).τ.app _) :
    v.airMap s f = v.airMap s g ≫ₐ (air s v.lamp).depth _ := by
  unfold Viewer.airMap
  rw [Fog.depth_obj, ← Fuse.map_seq]
  exact (air s v.lamp).map_congr e

lemma Office.Rules.division_pass_true {o : Office M D} {p q}
    (hp : o.Rules s p) (hq : o.Rules s q)
    {f g : MX M p.box q.box}
    (e : ∀ᶠ i in s.U.f, o.map f i = o.map g i ≫ₐ (o.lamp i).τ.app _)
    (ok : (o.lease s).pass false p q g) :
    (o.lease s).pass true p q f := by
  rw [hp.pass_false_iff hq] at ok
  rw [hp.pass_true_iff hq, Viewer.division_air _ e, Mor.seq_push]
  exact ((air s o.lamp).depth _).push_mono (ok _) |>.trans hq.good.deep

lemma Office.Roof.permeates [OpenWater] [AddCommGroup D] {e : Edict M D ι} {o : Office M D}
    {c : Coat.Paper M.R} (h : o.Roof e c) (b : c.Storage)
    {r : Reader M D} (read : (o.kiosk e.st b).passage.Reads r e.st e.head)
    {eyes : ∀ i, (M.bench i).Eye (H i)}
    (div : ∀ {x y} (f : MX M x y),
      (∀ᶠ i in e.st.U.f, ∀ k j l, (eyes i).map ((f.val i k).at j l).arr = 0) →
      ∃ g : MX M x y, ∀ᶠ i in e.st.U.f,
        o.map f i = o.map g i ≫ₐ (o.lamp i).τ.app _)
    (fl : o.Fluent e.st e.head) :
    r.Permeates e eyes := by
  intro p q hp hq w y f g a d eq
  have grow (k) : (o.lease e.st).pass false p q k := by
    have x := (hp.valuable fl.aboard.pad fl.heading).swarm
    have z := (hq.valuable fl.aboard.pad fl.heading).swarm
    have le := hp.1.choose_spec.approaches.le_of_le hq.1.choose_spec.approaches w
    have sq := (fl.regular.stretch _ _ (fl.regular.zone hp.2) _ z.white le).2
    intro bit
    rw [Bool.or_false, Office.rate, Office.rate, ← y]
    exact fl.aboard.sail.tight (sq bit) x z (k.tape _)
  obtain ⟨k,v⟩ := div (f - g) <| eq.mono fun i hi j l m =>
    ((eyes i).map_sub _ _).trans (sub_eq_zero.mpr (hi j l m))
  have pass := (h.tight hp).pass (h.tight hq) b
  have killed := (h.tight hp).division_pass_true (h.tight hq).toRules v (grow k)
  have guarded : e.guard.OK e.st.U (f - g) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using a.add h.good (d.smul h.good (-1))
  obtain ⟨u,z⟩ := read.kill hp hq (pass _ _ killed (h.guard _ guarded))
  have ok := pass _ _ (grow g) (h.guard _ d)
  simpa only [sub_add_cancel, z, zero_add] using (read.add hp hq u ok).2

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}

variable [AddCommGroup D] [OpenWater] [HarborCore]
variable {a : Arena x t s U f D ι}

public lemma Manor.permeates (h : a.Manor) (β : a.Ballot) (u : x.Reads) :
    (a.watch u).Permeates (a.edict β) ((.bare : x.Season).eyes t) := by
  exact (h.roof β).permeates (a.rd.storage a.v a.j.L)
    (a.kiosk.reads_turns _ _ _ rfl) (fun _ => divide_packet a _) h.key.fluent

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
