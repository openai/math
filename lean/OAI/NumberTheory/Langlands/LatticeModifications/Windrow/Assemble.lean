module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix.Layer
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Looking
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Profit
public import OAI.NumberTheory.Langlands.LatticeModifications.Sift
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.ClientCam
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid.StudioFactor

/-! # Layer sharing & price -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow

open DG _root_.CategoryTheory PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    {q : F.Prompt L m A} {T : Test ι}
    {i : Link q T} {r : Roller i}

/-- Detection doesn't require transport of differences around the price
cone: can simply access enough labels. -/
theorem Roller.Raw.detects [RoofLaw]
    (c : r.Raw)
    (tails : q.Y.Tails)
    (t : T.Good)
    (rich : ∀ l, ∃ p, T.label p = l ∧ T.rank p = 1 ∧ r.Shared p) :
    r.Detects := by
  intro xs x y f g e
  have lit (x) : (T.portrait q.Y.metal).Lit (peek i (F.X L m x)) :=
    (c.high x).mono (fun p h => c.ok x p h)
  apply (Test.clean t.resolves).faithful (lit x) (lit y) f g
  exact Test.sift t.toRanked
    (fun p : {p // r.Shared p} => p.1)
    (fun l => by obtain ⟨p,a,b,h⟩ := rich l; exact ⟨⟨p,h⟩,a,b⟩)
    f g (by
      have high (zs : List F.seeds.Obj) : ∀ᶠ p in T.high, ∀ z ∈ zs, r.live z p := by
        induction zs with
        | nil => exact Filter.Eventually.of_forall fun _ _ h => (List.not_mem_nil h).elim
        | cons a _ ih =>
          filter_upwards [c.high a, ih] with _ h k z hz
          rcases List.mem_cons.mp hz with rfl|j
          · exact h
          · exact k _ j
      filter_upwards [high xs,c.high x,c.high y] with p live lx ly j eq _
      have ok := tails.ff (c.ok x p lx) (c.ok y p ly)
      exact ok.injective (e p (eq ▸ j.2) live))

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix

open DG _root_.CategoryTheory Supply PIT Emission Bonus FullTest Pair.Illum Wisp
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

lemma rim_refl {A C : Ac.{0}} (F : AF A C) {x : A} {z : C}
    {u v : Mor z (F x)} (h : u = v) :
    u = v ≫ₐ F.map (aid x) := by rw [F.map_aid,Mor.seq_aid,h]

lemma step_refl {A : Ac.{0}} [Tensor A] {x y z : A}
    (f : Mor (x ⊗ₒ y) z) :
    (aid x ⊗ₐ aid y) ≫ₐ f = f ≫ₐ aid z := by
  rw [tMap_aid,Mor.aid_seq,Mor.seq_aid]

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {c : Seal.Mode} {D₀ : Tale.Dress f U F c}
  {g : Pattern D₀} (d : Spool f U)
  {s : ℕ → ℕ} (u : Supplies g s)
  {π : (I → Tokens) → Prop} (a : (stock (port g) π).Arsenal s)
  {e : (port g).Extension} (cert : e.Certified) {z : (port g).Sibling c e}
  {loose : Bool} (w : WatchB (port g) π loose s g.gauge.ink z)

local notation "O" => D₀.O
local notation "P" => port g
local notation "Y" => g.gauge.ink
local notation "q" => D₀.prompt d g.bound g.ready
local notation "S" => stock P π
local notation "D" => studioB P π loose
local notation "line" => wing u a cert w

local notation "L" => layer d u a cert w

section Unity

variable (p : FullTest.Joint (port g) π)

local notation "pkt" => widen S loose p.right

theorem lives_there (x) : (L).live x pkt → (O).fol.roll.live x p.left := by
  rw [to_key g x]
  cases loose with
  | false => exact id
  | true => exact fun h => h.1

local notation "l" => legacy g p.left
local notation "r" => line pkt

/-- Comparisons supplied by Unity. -/
def Unites (i : (l).seen ≅ (r).seen) : Prop :=
  ∀ j (k) (h),
    i.hom.app ((P).earned c j) ≫ ((r).frame j h).hom = ((l).frame j k).hom

lemma row_key (j n h) :
    (q).row ((P).key j) n h = ((legacy g n).snap j h).hom := by
  let z := (q).l.wire ((P).key j) n h
  have t : ((q).c.tie z).hom = aid _ :=
    (U.ranked (fun _ => f.W.C)).map_aid _
  unfold Folio.Prompt.row
  erw [t,Mor.seq_aid]
  rfl

theorem adjust (i : (l).seen ≅ (r).seen) (hi : Unites u a cert w p i) (x h k) :
    (((l).induced (r) i).app _).hom ≫ₐ ((L).rim x pkt h).hom =
      (q).row x p.left k := by
  revert h k; rw [to_key g x]; intro h k
  erw [row_key]
  let t := i.hom.app ((P).earned c x.1)
  have e := (l).settle (r) k h t (𝟙 _)
    (by erw [CategoryTheory.Functor.map_id,Category.comp_id]; exact hi x.1 k h)
  change (q).Y.H0.map t ≫ₐ ((r).value x.1 h).hom ≫ₐ _ = _
  change _ = _ ≫ₐ aid _ at e
  erw [← Mor.seq_assoc,e,Mor.seq_aid]
  rfl

/-- Unity comparisons make Windrow joints; they are literally
the identity on raw wires. -/
def joint (i : (l).seen ≅ (r).seen) (hi : Unites u a cert w p i) :
    (L).Joint p.left pkt where
  live := lives_there d u a cert w p
  wire _ _ := IsoA.refl _
  cmp := (l).induced (r) i
  rim x h := rim_refl (q).c.F (adjust d u a cert w p i hi x h _)
  step _ _ _ _ := step_refl _

end Unity

theorem unites_strict
    (v : (P).Monitor s Y π z) (un : (P).Unity s)
    (p : FullTest.Joint P π) (r : (small P).test.rank p.left = 1) :
    ∃ i, Unites (loose := false) u a cert v p i := by
  obtain ⟨i,h⟩ := un Y (Wisp.good g) π a c cert z v (sight g) p r
  exact ⟨i,fun j k _ => h j k⟩

theorem unites
    (un : (P).Unity s) (gl : (P).Glider s)
    (p : FullTest.Joint P π) (r : (small P).test.rank p.left = 1) :
    ∃ i, Unites u a cert w p i := by
  cases loose with
  | false => exact unites_strict u a cert w un p r
  | true =>
    obtain ⟨v,hv⟩ := gl Y (Wisp.good g) π a c cert z w
    obtain ⟨i,-,hi⟩ := hv p.right
    obtain ⟨j,hj⟩ := unites_strict u a cert v un p r
    refine ⟨j ≪≫ i,fun x k l => ?_⟩
    change (j.hom.app _ ≫ i.hom.app _) ≫ (w.iso x _ l).hom = _
    erw [Category.assoc,hi x k l]
    exact hj x k k

variable [CanvasLaw]

theorem rates
    (p : Licence.Profit ((P).F.degrees s) D ((P).F.light s) c ((P).A.sec c) z.seeds) :
    Rates (visit d w) := by
  have v := p.lease.1
  have y := Wisp.good g
  have good := v.priced y
  obtain ⟨Q,charter,eq⟩ := Licence.tariff v.rich p.axis p.cone y.metal (h := good.feasible)
  refine ⟨Q,fun z _ => c.complete (charter.complete z),
    fun _ hz => DMap.shows_one.mpr (w.display charter hz),?_⟩
  intro _ _ h z hz
  erw [eq hz]
  exact v.post_factor y.metal hz h

/-- Price prerequisite and joint-packet detection. -/
theorem assembled [Interop]
    {p k} (age : D₀.y.Age U p s k F D₀.m)
    (un : (P).Unity s) (gl : (P).Glider s)
    (pr : Licence.Profit ((P).F.degrees s) D ((P).F.light s) c ((P).A.sec c) z.seeds) :
    (L).Ready := by
  have v := pr.lease.1
  have raw := raw d u a cert w age v
  refine ⟨v.rich.resolves,rates d w pr,raw,raw.detects g.ready.tails v.rich.toGood ?_⟩
  intro x
  obtain ⟨j,h,r⟩ := Interop.joint P age a x
  obtain ⟨i,k⟩ := unites u a cert w un gl j r
  exact ⟨widen S loose j.right,h,r,_,⟨joint d u a cert w j i k⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix
