module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# The spectator property

As long as we know a comparison is natural on the venue,
the spectator square with the actual installation readings is automatic.
We test by fresh active columns supported in the seed region.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp

open DG _root_.CategoryTheory Supply PIT Emission Bonus
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Active in
private theorem head_ext {A T : Ac} [Tensor A] {F : AF A T} {D : Active F}
    {B : D.Bank} {a X : A} {fresh : In F a → Prop}
    (s : B.Split a (fun _ q => fresh q))
    {Z} {f g : Mor (F (X ⊗ₒ a)) Z}
    (e : ∀ q, B.ok q → fresh q → D.headIn X q ≫ₐ f = D.headIn X q ≫ₐ g) :
    f = g := by
  have h := s (fun v => D.wl X v ≫ₐ f = D.wl X v ≫ₐ g) (by simp)
    (fun v w i j => by rw [Active.wl_add,Mor.add_seq,i,j,Mor.add_seq])
    (fun p q _ h k => by rw [← head_pair, Mor.seq_assoc, e q h k, Mor.seq_assoc])
  simpa using h


open scoped Ac in
private theorem frame_left {T : Ac} {a b c d x : T} (i : IsoA a b) (j : IsoA c d)
    (m : Mor a c) (n : Mor b d) (p : Mor b x) (q : Mor x d)
    (h : m ≫ₐ j.hom = i.hom ≫ₐ n) (k : n = p ≫ₐ q) :
    i.inv ≫ₐ m = p ≫ₐ q ≫ₐ j.inv := by
  apply j.hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc,h,IsoA.inv_hom_seq,k,Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]

private theorem comp {T : Ac} {a b c d v w : T} (i : IsoA a c) (j : IsoA b d)
    (k : IsoA c v) (l : IsoA d w) (f : Mor a b) (g : Mor c d) (h : Mor v w)
    (h' : Mor v w)
    (fst : f ≫ₐ j.hom = i.hom ≫ₐ g) (snd : g ≫ₐ l.hom = k.hom ≫ₐ h')
    (eq : h = h') :
    f ≫ₐ (j.trans l).hom = (i.trans k).hom ≫ₐ h := by
  rw [IsoA.trans_hom,IsoA.trans_hom,← Mor.seq_assoc,fst,Mor.seq_assoc,snd,eq,Mor.seq_assoc]

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {c : Seal.Mode} {D₀ : Tale.Dress f U F c}
  (g : Pattern D₀)


local notation "P" => port g
local notation "M" => Bonus.Port.M P
local notation "r" => g.gauge
local notation "E" => f.see U
local notation "τ" => threads g


open Active
variable {g} (e : Spool f U)
local notation "D" => e.toEcho.A
local notation "V" => e.toEcho.d.vault
local notation "R" => Bench.Binding.render (f.binding I) e.step
local notation "s" => f.zone U

namespace Line
variable (x : Line g)

abbrev sky (x : Line g) (i) := x.seen.obj ((P).earned c i)
abbrev box (x : Line g) (i) := (stamp g x.sheet i).box

section
variable (y : Line g) {i j : (port g).V}

/-- Naturality after H0 settlement. -/
lemma settle (h k) (v : x.sky i ⟶ y.sky j)
    (morph : bill g x.sheet i ⟶ bill g y.sheet j)
    (eq : v ≫ (y.frame j k).hom = (x.frame i h).hom ≫ (r).ink.up.map morph) :
    (r).Y.H0.map v ≫ₐ (y.value j k).hom = (x.value i h).hom ≫ₐ morph := by
  have h' :
      v ≫ₐ (y.frame j k).hom =
      (x.frame i h).hom ≫ₐ (r).Y.rise.map morph := eq
  change (r).Y.H0.map _ ≫ₐ (r).Y.H0.map _ ≫ₐ _ = (_ ≫ₐ _) ≫ₐ _
  erw [← raₐ% AF.map_seq,h',AF.map_seq,Mor.seq_assoc,Mor.seq_assoc]
  exact congrArg ((r).Y.H0.map (x.frame i h).hom ≫ₐ ·) (g.ready.tails.settle.natural morph)

abbrev matrix (d : MX M (x.box i) (y.box j)) :
    bill g x.sheet i ⟶ bill g y.sheet j :=
  (P).bill.reader.map _ _ d

abbrev fire (h k) (d : MX M (x.box i) (y.box j)) :
    Bench.Thread.Arr (x.thread i h) (y.thread j k) :=
  fun year => d.fire year ()

/-- If given by a matrix, then even through the explicit sequence of annual wires. -/
lemma stroke (h k) (v : x.sky i ⟶ y.sky j)
    (d : MX M (x.box i) (y.box j))
    (eq : v ≫ (y.frame j k).hom = (x.frame i h).hom ≫ (r).ink.up.map (x.matrix y d)) :
    (r).Y.H0.map v ≫ₐ (y.snap j k).hom =
      (x.snap i h).hom ≫ₐ (R).showArr (x.fire y h k d) := by
  have ra :
      x.matrix y d ≫ₐ (y.row j k).hom =
      (x.row i h).hom ≫ₐ (f.setting U).arr (x.fire y h k d) :=
    (f.setting U).plan.totalMap_hom ..
  have ea : (R).showArr (x.fire y h k d) =
      (f.setting U).arr (x.fire y h k d) :=
    (f.setting U).plan.map_congr _ _ fun year => f.tight.arr_bind _
  exact comp _ _ _ _ _ _ _ _ (x.settle y h k v _ eq) ra ea

end

/-- Action of a seed edge on the packet. -/
abbrev act {i j : (P).V} (d : (P).Old i j) : MX M (x.box i) (x.box j) :=
  (P).bill.stampMX (i := (P).key i) (j := (P).key j) d.shoot.mx x.sheet

end Line

attribute [local instance] Rollout.tools

/-- Work with all active columns supported in the seed region.
The same column yields a single venue edge playing simultaneously on every evaluation.
-/
theorem seat_edge (j : (P).V) (b : τ) (p : In E (f.via U b)) (hp : (V).holds s p) :
    ∃ d : (P).Old j (seat g j b), ∀ (x : Line g) l,
      (x.read j l).hom ≫ₐ x.Γ.map ((P).due c d) =
        (D).headIn (x.wire j l) p ≫ₐ (x.installed j l b).hom := by
  have cl := (f.binding I).clear e.step
  obtain ⟨t,h,t_eq⟩ : ∃ t : Bench.Thread.Arr (tUnit _) b,
      Bench.Thread.Supported (fun _ => f.regionSeed) t ∧
        (R).showArr t = (E).map (R).via.unit.inv ≫ₐ p :=
    cl.lift e.shared.bank (((V).bank s).seq (((V).bank s).map _) hp)
  let d : (P).Old j (seat g j b) := {
    shoot := fun i => Column.into _ (t i) ((M).R i) (j.val.atom i)
    legal := {
      width := .of_forall fun _ => le_refl _
      accepts := .of_forall fun _ => trivial
      supports := h.mono fun i hi => Rollout.supports_into _ _ _ _ hi } }
  refine ⟨d,fun x l => ?_⟩
  have enters : (R).showArr (x.fire x l (x.seat_live j b l) (x.act d)) =
      (D).headIn (x.wire j l) p ≫ₐ (E).map (x.step j l b).hom :=
    cl.toGenuine.enter (d := x.rollout j l b) t_eq
      (.of_forall fun i => Rollout.step_in _ _ _ _ _ (t i))
  exact frame_left _ _ _ _ _ _ (x.stroke e x l _ _ (x.act d) (x.edge d _ _)) enters

theorem natural (x y : Line g) (σ : AT x.Γ y.Γ) (j h k) (b : τ) :
    (x.installed j h b).hom ≫ₐ σ.app _ =
      (D).wr (x.shift y σ j h k) (f.via U b) ≫ₐ (y.installed j k b).hom := by
  let δ := x.shift y σ j h k
  have read_eq : δ ≫ₐ (y.read j k).hom = (x.read j h).hom ≫ₐ σ.app _ := by
    simp [δ, Line.shift]
  obtain ⟨u,hu,t⟩ := e.toEcho.d.exists_tiny δ
  have fresh : ((V).bank s).Split (f.via U b) (fun _ q => (D).Commute δ q) :=
    ((f.binding I).clear e.step).deep.fresh e.shared.bank _ u hu _
      fun _ _ _ l => (V).commute t l disjoint_sdiff_self_right
  refine head_ext fresh ?_
  intro q hq pass
  obtain ⟨d,use⟩ := seat_edge e j b q hq
  erw [← raₐ% use x h, σ.natural, ← raₐ% (D).slide_in pass, ← use y k,
    ← raₐ% read_eq]

/-- Equivalently, the square between `step` readings. -/
theorem through (x y : Line g) (σ : AT x.Γ y.Γ) (j h k) (b : τ) :
    (D).wr (x.shift y σ j h k) (f.via U b) ≫ₐ (E).map (y.step j k b).hom =
      (E).map (x.step j h b).hom ≫ₐ
        x.shift y σ _ (x.seat_live j b h) (y.seat_live j b k) := by
  refine (y.read _ (y.seat_live j b k)).hom_isIso.cancel_right.mp ?_
  dsimp only [Line.shift]
  rw [Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  symm
  rw [← Mor.seq_assoc]
  exact natural e x y σ j h k b

/-- The Wisp square. No extra assumptions on the comparison. -/
theorem square (x y : Line g) (σ : AI x.Γ y.Γ) : x.Agrees y e σ :=
  natural e x y σ.hom

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp
