module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company.Premiere
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner.Prizes
import OAI.NumberTheory.Langlands.LatticeModifications.EnamelFence

/-!
# Choral packing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company.Premiere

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

variable {co : Company tr Z} {g : Baton b h d.book}
  (showing : Premiere co d g)
include showing

omit [∀ i, Subsingleton (Eval (C i))] in
/-- Every row probe agrees after splitting, since the tickets use
one and the same panel, and the row voice restricts to the
individual voices on the corresponding badge sets. -/
lemma split (W : Directory g.score d) (j : n) :
    ∀ᶠ i in U.f, ∀ x s,
      ((co.band b d N).send j i).push (co.tag (g.tag tr.vz) W i x (row j s)) =
      diamond (d.tempo v i).H
        (rapidTag (g.tag (tr.vx j)) W co.lead i x)
        (gentleTag (g.tag (tr.vy j)) W (co.slow j) i x s) := by
  have left := showing.left j
  have right := showing.right j
  filter_upwards [
    g.split (tr.vx j) (tr.vy j) tr.vz (tr.cat j)
      (left.dress.toStall.live showing.nz) (right.dress.toStall.live showing.nz),
    left.fire.vote, right.fire.vote] with i split L R
  intro x s
  rw [tag, split]
  have send := send_enamel (v.W_pos i).le (r.bundleMerge (b.q i) P (tr.cat j) i)
  refine (send _ _ _).trans ?_
  have zero (a) (ha : a ∈ tr.Y j) : (d.startTint co.lead) a = (0 : Tint) a :=
    co.lead_silent _ ha
  rw [Day.total_tempo, (L _).same (fun _ _ => rfl) (co.west j s),
    (R _).same zero (co.east j s)]
  rfl

omit [∀ i, Subsingleton (Eval (C i))] in
lemma finale [Fintype n] :
    (co.band b d N).Sings (Fintype.card (Ax S)) d.Q (co.coins b d)
      (d.toFestival.multiplier * (N.area / d.z ^ Fintype.card (S.Pegboard Z))) := by
  have lead : h.Admits h.leads := showing.lead.symm ▸ showing.parent.admitted
  obtain ⟨W⟩ := Directory.make g.score d lead
  refine ⟨showing.rates, W.roll, ?_, W.scale co.lead, fun j => W.scale (co.slow j),
    fun j => rapidTag (g.tag (tr.vx j)) W co.lead,
    fun j => gentleTag (g.tag (tr.vy j)) W (co.slow j),
    co.tag (g.tag tr.vz) W,
    ?_, ?_, chorus showing.parent showing.lead W showing.parent.par,
    showing.split W⟩
  · have cnt := W.count
    rw [Day.adjust] at cnt
    rw [showing.grain, ← mul_div_assoc, mul_comm _ N.area, mul_div_assoc]
    exact cnt
  · intro j
    rw [showing.grain]
    exact (showing.left j).rapid W showing.lead (showing.left j).par
  · intro j
    rw [showing.grain]
    have vary : h.Slower (co.slow j) := by
      intro k
      change _ ≠ h.leads.lead k
      rw [showing.lead]
      exact co.slower j k
    exact (showing.right j).gentle W vary (showing.right_par j)

omit showing in
lemma bank [HasStucco.{u} S] [U.CI] [Fintype n]
    (pier : Pier.{u} f l) (fc : Forecast r b) (slow : f.SlowService.{u} l)
    (co : Company tr Z) (nz : Z.Nonempty) :
    tr.Rehearsed b Z := by
  refine ⟨fun _ => co.lead.tint, fun j => (co.slow j).tint,
    fun j => (co.left j).tuned, fun j => (co.right j).tuned, ?_⟩
  intro p₁ p₂ Q B _
  obtain ⟨fest, rfl, rfl, rfl, size⟩ := Festival.make p₁ p₂ Q tr.G.card
  refine ⟨_, _, fest.air, fest.lead.fit, fest.follow.fit,
    fest.multiplier, fest.allowed, ?_⟩
  intro point x y w _ _ clear₁ clear₂
  refine ⟨fest.spare (x+y+w), ?_⟩
  intro z hz
  let d : Day Z (Ax S) :=
    ⟨fest, z, point, x, y, w, hz, clear₁.b_pos.le, clear₂.b_pos.le,
      clear₁.w_pos⟩
  refine ⟨co.coins b d, ?_⟩
  intro N bk clear _
  obtain ⟨_, _, showing⟩ := co.premiere d pier fc slow nz size.ge bk clear
  exact showing.finale

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company.Premiere
