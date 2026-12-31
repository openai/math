module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company.Fanfare
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner.Calibrate
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Baton.Conduct

/-!
# Premiere: all words billed at once
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

open Chorale

variable {d : Day Z (Ax S)}

open Theater Singer Headliner
variable {n : Type} {tr : Troupe r U n}

/-- A baton playing at one theater in a company day. -/
structure Premiere (co : Company tr Z) (d : Day Z (Ax S))
    (g : Baton b h d.book) : Prop where
  nz : Z.Nonempty
  lead : h.leads = co.lead
  parent : Headliner d co.lead g.score (g.tag tr.vz)
  left (j) : Headliner d co.lead g.score (g.tag (tr.vx j))
  right (j) : Headliner d (co.slow j) g.score (g.tag (tr.vy j))

lemma premiere [HasStucco.{u} S] [U.CI]
    (co : Company tr Z) (d : Day Z (Ax S))
    (pier : Pier.{u} f l) (fc : Forecast r b) (slow : f.SlowService.{u} l)
    (nz : Z.Nonempty) (size : tr.G.card ≤ d.maxCards)
    (bk : tr.Booked N) (clear : d.air.Clear N.cone d.point d.x d.w) :
    ∃ h : Theater N v, ∃ g : Baton b h d.book, Premiere co d g := by
  have dr : tr.parent.Dress N co.lead := ⟨bk.z, co.parent⟩
  obtain ⟨h, z, step, lead, run, inside⟩ :=
    open_theater pier dr v (z := d.center) (η := d.step)
      (fun k => d.lead.clear d.depth k clear (fun _ hp =>
        N.goodCone.smul_mem d.depth hp k))
  have site : d.Site h := ⟨z, step⟩
  obtain ⟨g⟩ := get_baton pier slow b h d.book
  have smaller {A} (x : r.Valid U A) {cast}
      (dress : (plain x).Dress N cast) (sub : A ⊆ tr.G) :
      Headliner d cast g.score (g.tag x) :=
    (g.spoken pier fc nz run _ (inside.mono sub) dress).bill pier site nz
      ((Finset.card_le_card sub).trans size)
  exact ⟨h, g, nz, lead, smaller tr.vz dr le_rfl,
    fun j => smaller _ ⟨bk.x j, co.left j⟩ (tr.cat j).left,
    fun j => smaller _ ⟨bk.y' j, co.right j⟩ (tr.cat j).right⟩

/-- Assemble band. At the end this is definitionally
the requested `Troupe.band`. -/
def band (co : Company tr Z) (b : Audio f C P v) (d : Day Z (Ax S))
    (N : Stand r.v Z) : Chorale.Band U C n Z where
  b := d.tempo v
  X j := d.left.piece b (tr.left j) N co.lead
  Y j := d.right.piece b (tr.right j) N (co.slow j)
  Z := d.ensemble b tr.parent N
  send j i := prefArrow (v.W i) (((b.counter r).split (tr.cat j)).send i)

/-- Coins don't depend on the stand N. -/
def coins (co : Company tr Z) (b : Audio f C P v) (d : Day Z (Ax S)) :
    Coins I n where
  g := d.grain r co.lead
  x j := (tr.left j).nominal b co.lead
  y j i := tr.parent.nominal b co.lead i / (tr.left j).nominal b co.lead i
  z := tr.parent.nominal b co.lead

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] [Serre.Available] in
lemma buck (tr : Troupe r U n) (j) (i) :
    tr.parent.buck b i = (tr.left j).buck b i * (tr.right j).buck b i :=
  (show Cleave tr.parent from
    ⟨_, _, tr.cat j, (fun ne => (ne rfl).elim), tr.vx j, tr.vy j⟩).buck b i

namespace Premiere

variable {co : Company tr Z} {g : Baton b h d.book}
  (showing : Premiere co d g)
include showing

section

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

lemma grain : (co.coins b d).g = h.grain d :=
  congrArg (d.grain r) showing.lead.symm

lemma right_par (j) :
    Par U ((tr.right j).buck b) ((co.coins b d).y j) :=
  showing.parent.par.quotient (showing.left j).par (buck tr j)

end

omit [∀ i, Subsingleton (Eval (C i))] in
lemma rates : (co.band b d N).Rates (Fintype.card (Ax S)) d.Q (co.coins b d) := by
  refine Eventually.of_forall fun i => ?_
  have p : 0 < (co.coins b d).g i :=
    div_pos (showing.parent.dress.purse_pos i) d.interest_pos
  refine ⟨p, showing.parent.par.right i, d.ticket _ i, ?_⟩
  intro j
  have x := (showing.left j).par.right i
  exact ⟨x, (showing.right_par j).right i, (mul_div_cancel₀ _ x.ne').symm, d.ticket _ i⟩

end Premiere

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company
