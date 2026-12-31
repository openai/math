module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.CadenceWorld
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.ProgramPad
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Voices to speakers

A single sound run gives a program reading precisely any charges
on positive quotients with box kernel certified in its cable.
We don't need an explicit kernel on any other label.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Filter Topology

variable [Serre.Available.{0}] [BUP.Law]

namespace Oratorio

lemma Symphony.length {I : Type} {g : Gauge I} {v : I → Venue} {s : Format}
    {x : Orchestra g v s} (r : Symphony x)
    {a : house v} {U : Sb (x.L.wire s.box ⊗ₒ a)}
    {T : x.C.ac} {q : Mor (x.seed.w a) T}
    (e : x.G.Epi q) (mask : (x.seed.output q s.box).ker = x.seed.real.sub U)
    (test : r.cert U) :
    r.val T = (tempo g v).ℓ (r.prog.after U).quot := by
  let i := x.insert _ a r.battery
  apply r.live.earn (q := i.hom ≫ₐ q) _ _ test
  · refine ⟨x.pos _, e.target, fun l => ?_⟩
    rw [AF.map_seq]
    exact ((x.G.eval _).iso i).hom_epic.seq (e.epic l)
  · have t : x.seed.output (i.hom ≫ₐ q) s.box =
        (x.seed.back s.box i).hom ≫ₐ x.seed.output q s.box := by
      simp [Seed.back,Seed.output]
    rw [t,Mor.ker_seq,mask,← x.push r.battery s.box U,
      (x.seed.back s.box i).hom_monic.pull_push]

end Oratorio

namespace Cadence

open Oratorio


variable [ScopeAPI] {v : Venue} {s : Format} {x : Player v s}
  (U : UFrame ℕ) (Q : Batteries v.S)
  {χ : x.base.cat → ℝ} {r : Run x.x}

omit [BUP.Law] in
public lemma bounded (h : r.Sound χ) : Bounded U x χ :=
  ⟨fun _ => h.charge, fun _ => h.charge_bound⟩

def symphony (h : r.Sound χ) : Symphony (over U x) := ⟨fun _ => ⟨_,_,h⟩⟩

lemma reads (h : r.Sound χ) {B} (b : len v.S B = 1) (hb : Q.ok (B ⊗ₒ r.p.bat)) :
    Reads U x.x Q χ (r.p.expand B) (symphony U h).cert := by
  let z := symphony U h
  apply (reads_iff (bounded U h)).mpr
  refine ⟨fun _ => hb, { z.valid.closed with
    amplify := fun ok t => z.valid.closed.amplify (fun _ => Q.one (ok _)) t }, ?_⟩
  intro a V T f e mask test
  let g := Gauge.one U
  refine (z.length e mask test).trans ?_
  refine (g.quot ((coords_self V).after (fun _ => r.p))).trans (Eq.trans ?_
    (g.quot ((coords_self V).after (fun _ => r.p.expand B))).symm)
  exact g.congr (.of_forall fun _ =>
    (r.p.expand_after (len v.S) (fun _ => by simp [b]) _).symm)


lemma beat (h : r.Sound χ) : BackBeat (x := x.x) (symphony U h).cert := by
  intro a B hb V
  let w := symphony U h
  rw [w.cert_iff (coords_self V),w.cert_iff ((coords_self V).amp B)]
  refine iff_of_eq (congrArg (· = _) ?_)
  exact
    ((Gauge.one U).congr (.of_forall fun i => (w.sound i).amplify _ (hb i)))

public lemma vocal (x : Player v s) : Vocal x.x where
  programsFull Q χ h enough E ce := by
    obtain ⟨r,hr,t⟩ := h E ce
    obtain ⟨B,b,hb⟩ := enough r.p.bat hr.battery
    refine ⟨_, fun U => ⟨_,reads U Q hr b hb,?_,beat U hr⟩⟩
    intro a ha e
    exact (symphony U hr).certify (pack_coords _) (fun n => t (a n) (ha n))
      ((Gauge.tends ..).mpr e)

public lemma speaks_expand {c : Base v.S} {t} {y : Station c t}
    {g : Session x.x y} (e : Tendsto g.err U.f (𝓝 0))
    (h : r.Sound χ) (tracks : ∀ n, (g.pad n).Tracks r (g.err n))
    {B} (b : len v.S B = 1) (hb : Q.ok (B ⊗ₒ r.p.bat)) :
    Speaks U g Q χ (r.p.expand B) :=
  ⟨_, reads U Q h b hb, fun j =>
    (symphony U h).certify (pack_coords _) (fun n => tracks n j) ((Gauge.tends ..).mpr e)⟩

end Cadence
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
