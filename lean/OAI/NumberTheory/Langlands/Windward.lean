module

public import OAI.NumberTheory.Langlands.Sprig
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PMSkiff
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.Tow
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-! # Distinguished exact matrices and specialization of their solution projections -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.bipro

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D]

def Loaded {J K L : Type} [Finite J] [Finite K] [Finite L]
    {X : J → C} {Y : K → C} {Z : L → C}
    (j : J) (f : ∀ k j, Mor (X j) (Y k)) (g : ∀ l k, Mor (Y k) (Z l)) :=
  ExactA (matrix f) (matrix g) ∧ (proj X j).push (matrix f).ker = ⊤

private lemma pass {X Y Z X' Y' Z' T : C}
    {f : Mor X Y} {g : Mor Y Z} {f' : Mor X' Y'} {g' : Mor Y' Z'}
    {p : Mor X T} {p' : Mor X' T}
    (a : IsoA X X') (b : IsoA Y Y') (c : IsoA Z Z')
    (u : f ≫ₐ b.hom = a.hom ≫ₐ f') (v : g ≫ₐ c.hom = b.hom ≫ₐ g')
    (t : a.hom ≫ₐ p' = p)
    (ex : ExactA f g) (top : p.push f.ker = ⊤) :
    ExactA f' g' ∧ p'.push f'.ker = ⊤ := by
  refine ⟨ex.of_iso a b c u v, ?_⟩
  rw [← t, ← b.hom_monic.ker_seq f, u, Mor.ker_seq, Mor.seq_push, a.hom_epic.push_pull] at top
  exact top

variable {J K L W : Type} [Finite J] [Finite K] [Finite L] [Finite W]
  {X : J → C} {Y : K → C} {Z : L → C}
  {f : ∀ k j, Mor (X j) (Y k)} {g : ∀ l k, Mor (Y k) (Z l)}

lemma Loaded.map {j} (h : Loaded j f g) (F : AF C D) (u : F.Exact) :
    Loaded j (fun k j => F.map (f k j)) (fun l k => F.map (g l k)) := by
  apply pass (F.biproIso X) (F.biproIso Y) (F.biproIso Z)
    (F.biproIso_matrix f) (F.biproIso_matrix g) (F.biproIso_hom_proj ..)
    (u.map_exact h.1)
  rw [← u.sub_ker, ← u.sub_push, h.2, F.sub_top]

lemma Loaded.head (e : Option W ≃ J)
    (solve : HeadCovered (fun k j => f k (e j)))
    (exact : (tailMx (fun k j => f k (e j))).range = (matrix g).ker) :
    Loaded (e none) f g := by
  refine pass (reindex X e) (.refl _) (.refl _) ?_ (by simp)
    (reindex_hom_proj ..) (solve.exact (ExactA.iff_range.mpr exact)) solve.projects
  apply ext_out
  intro i
  simp only [IsoA.refl_hom, Mor.seq_aid]
  rw [← Mor.seq_assoc, incl_reindex_hom, incl_matrix, incl_matrix]

end OAI.NumberTheory.Langlands.bipro

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Hem

open Filter
open scoped Ac _root_.Topology

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}
variable [Serre.Available.{0}]
variable (s : p.Storage) {x y z : Hem e m}
variable (j : x.idx) (v : Reel e m p n)
variable {f : x.Cells y} {g : x.Arrow y} {f' : y.Cells z} {g' : y.Arrow z}

private lemma clear_smoke (r t : Strip e m) (a : r.Arr t)
    (u : ∀ i, Sb ((e i).eval (r i).wire)) (w : ∀ i, Sb ((e i).eval (t i).wire))
    (h : (v.rinse t).down (m.plan.sub _ w) ≤
      (v.edge r t a).push ((v.rinse r).down (m.plan.sub _ u))) :
    Tendsto (fun i => n.factor i * gap ((v.film i).wash _ (w i))
      (((v.film i).sp (a i)).push ((v.film i).wash _ (u i)))) U.f (𝓝 0) := by
  rw [Reel.edge, Bulk.Rinse.down_sub, Bulk.Rinse.down_sub] at h
  erw [← ULPlan.sub_push] at h
  have g := (n.sub_le_iff ..).mp h
  exact g

-- Compare Fold, Reads.turn_full. No need to invoice:
-- we track the image of the cut itself under Wash.

private lemma rinse_proj (S) :
    (v.edge (x.total s).strip (x.term j).strip (x.proj s j)).push
      ((v.q (x.total s).strip).pull S) =
    (v.q (x.term j).strip).pull (((x.turn s v).proj j).push S) := by
  have po := x.proj_good s j
  have ii := x.incl_good s j
  refine Sq.push_pull_split (v.map_square po (x.proj_fits s j))
    (v.map_square ii (x.incl_fits s j)) ?_ _
  rw [← v.edge_seq ii po]
  simp only [diag, Reel.edge_id]

lemma Reads.smoke (h : x.Reads y p f g) (h' : y.Reads z p f' g')
    (hx : x.Small) (hy : y.Small)
    (ex : ExactA (bipro.matrix g) (bipro.matrix g'))
    (ex' : bipro.Loaded j (x.turnArrow y v g) (y.turnArrow z v g'))
    (roof : ∀ i, Sb ((e i).eval ((x.term j).strip i).wire))
    (load : ∀ i, Sb ((e i).eval ((x.total s).strip i).wire))
    (high : m.plan.sub (x.term j).strip.ambient roof ≤ (x.term j).strip.q.hi)
    (holds : m.plan.sub (x.total s).strip.ambient
        ((x.total s).kernel (y.total s) (x.block s y f)) ≤
      m.plan.sub (x.total s).strip.ambient load) :
    Tendsto (fun i => n.factor i *
      gap ((v.film i).wash _ (roof i))
        (((v.film i).sp (x.proj s j i)).push ((v.film i).wash _ (load i))))
      U.f (𝓝 0) := by
  let a := v.rinse (x.total s).strip
  let b := v.rinse (x.term j).strip
  apply clear_smoke v (x.total s).strip (x.term j).strip (x.proj s j)
  refine (b.mono high).trans (le_trans ?_ (Mor.push_mono _ (a.mono holds)))

  rw [← (h.total s).sends.pull_ker, v.down_pull,
    (h.tight s v h' hy ex ex'.1).down_ker (hx.total s),
    rinse_proj, h.map_total, BiproData.blockMap_select, ex'.2, Sq.pull_top]
  exact (v.plate _).hi.le

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Hem

end
end

/-! # Mast of a clearing skiff: sleeves assembled using lease-tight clips -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Coat
open scoped Ac

variable {I D : Type} {M : Machine I}
variable {d : Term I D}
variable [AddCommGroup D] {c : Challenge M d}

namespace Challenge

section

variable (c) (q : c.Next) (x : Sheet M.N D) (r : Reader M D)

abbrev boom (k j) :=
  r.map (x * c.men j) (x * c.dest k) ((c.muster k j).wl x.box)

abbrev wake (j k) :=
  r.map (x * c.dest k) (x * q.dest j) ((q.map k j).wl x.box)

abbrev Boats :=
  bipro.Loaded c.captain (c.boom x r) (c.wake q x r)

end

private def opt (α : Type) : Option α ≃ (Unit ⊕ α) where
  toFun
    | none => .inl ()
    | some x => .inr x
  invFun
    | .inl _ => none
    | .inr x => some x
  left_inv _ := by cases ‹Option α› <;> rfl
  right_inv _ := by cases ‹Unit ⊕ α› <;> rfl

lemma boats (q : c.Next) (r : Reader M D) (x : Context M D)
    (h : c.Solved r x) (k : q.Exact r x) :
    c.Boats q x.sheet r :=
  bipro.Loaded.head (opt _) h k

end Challenge

namespace KSkiff

open CategoryTheory.Langlands

variable [Serre.Available.{0}]
variable (s : KSkiff c) (t : Station I)

abbrev air := ridge t.U s.office.ink
abbrev kiosk := s.office.kiosk t s.adder

abbrev next (q : c.Next) (j k) := (q.map k j).wl s.lead.box

abbrev mast {J : Fidx} (z : J → Sheet M.N D) : Tree s.eye M.R :=
  ⟨J, fun j => (s.kiosk t).vine (s.shifted (z j))⟩

abbrev hem {J : Fidx} (z : J → Sheet M.N D) :=
  (s.mast t z).hem s.adder (s.air t)

lemma small {J : Fidx} (z : J → Sheet M.N D) :
    (s.hem t z).Small := fun _ => (s.kiosk t).tame _

abbrev x := s.hem t c.men
abbrev y := s.hem t c.dest
abbrev z (q : c.Next) := s.hem t q.dest

abbrev cells : (s.x t).Cells (s.y t) :=
  (s.mast t c.men).cells s.adder (s.air t) (s.mast t c.dest) s.mat

abbrev cells' (q : c.Next) : (s.y t).Cells (s.z t q) :=
  fun j k => (s.kiosk t).cell _ _ (s.next q j k)

abbrev arrow : (s.x t).Arrow (s.y t) :=
  fun k j => (s.kiosk t).map _ _ (s.row k j)

abbrev arrow' (q : c.Next) : (s.y t).Arrow (s.z t q) :=
  fun j k => (s.kiosk t).map _ _ (s.next q j k)

structure Rigged (q : c.Next) : Prop where
  row (k j) : (s.kiosk t).License (s.shifted (c.men j)) (s.shifted (c.dest k)) (s.row k j)
  tail (j k) : (s.kiosk t).License (s.shifted (c.dest k)) (s.shifted (q.dest j)) (s.next q j k)
  home : c.Boats q s.lead (s.kiosk t).reader

open Filter
open scoped _root_.Topology

abbrev mastCut (i) :=
  (s.mast t c.men).kernel s.adder (s.mast t c.dest) s.mat i

abbrev pole := ((s.x t).term c.captain).strip
abbrev hatch := ((s.x t).total s.adder).strip

structure Trimmed : Prop where
  high : (s.air t).plan.sub (s.pole t).ambient (fun i => (s.head i).q.hi) ≤
    (s.pole t).q.hi
  low : (s.air t).plan.sub (s.hatch t).ambient (s.mastCut t) ≤
    (s.air t).plan.sub (s.hatch t).ambient s.hold

variable {L : I → Heart} {n : Air t.U L}

lemma sail {q : c.Next} (h : s.Rigged t q) (ok : s.Trimmed t)
    (v : Reel s.eye (s.air t) s.paper n) (ex : c.Boats q s.lead ((s.kiosk t).turns v)) :
    Tendsto (fun i => n.factor i * s.miss i (v.film i)) t.U.f (𝓝 0) := by
  have a : (s.x t).Reads (s.y t) s.paper (s.cells t) (s.arrow t) :=
    fun k j => (h.row k j).sends
  have b : (s.y t).Reads (s.z t q) s.paper (s.cells' t q) (s.arrow' t q) :=
    fun j k => (h.tail j k).sends
  have e₀ := bipro.Loaded.map h.home _ (foyer (s.air t).plan.cat).incl_exact
  have e₁ := bipro.Loaded.map ex _ (foyer n.plan.cat).incl_exact
  have p := a.smoke (x := s.x t) s.adder c.captain v b (s.small t c.men) (s.small t c.dest)
    e₀.1 e₁ (fun i => (s.head i).q.hi) s.hold ok.high ok.low
  exact p

end KSkiff
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

end
end

/-! # Comparing the raw bilge to a lease mast -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.ridge

open scoped Ac

variable {I : Type} (U : UFrame I) (p : I → Film)
variable [Serre.Available.{0}]
variable {X Y : ∀ i, (p i).C}

abbrev Afloat (a b : ∀ i, Sb (X i)) :=
  sub U p a ≤ sub U p b

namespace Afloat

variable {U p} {a b a' b' : ∀ i, Sb (X i)}

lemma of_le (h : ∀ i, a i ≤ b i) : Afloat U p a b :=
  (ridge U p).plan.sub_mono_ae _ (.of_forall h)

lemma inf (ha : Afloat U p a b) (hb : Afloat U p a' b') :
    Afloat U p (fun i => a i ⊓ a' i) (fun i => b i ⊓ b' i) := by
  unfold Afloat sub
  rw [ULPlan.sub_inf, ULPlan.sub_inf]
  exact inf_le_inf ha hb

lemma pull (f : ∀ i, Mor (Y i) (X i)) (h : Afloat U p a b) :
    Afloat U p (fun i => (f i).pull (a i)) (fun i => (f i).pull (b i)) := by
  let g := (ridge U p).plan.map ((ridge U p).obj Y) ((ridge U p).obj X) f
  have k := g.pull_mono h
  unfold sub g at k
  rw [← ULPlan.sub_pull, ← ULPlan.sub_pull] at k
  exact k

lemma all {J : Type} (d : Finset J) {a b : ∀ i, J → Sb (X i)}
    (h : ∀ j, Afloat U p (fun i => a i j) (fun i => b i j)) :
    Afloat U p (fun i => d.inf (a i)) (fun i => d.inf (b i)) := by
  classical
  induction d using Finset.induction_on with
  | empty => simp only [Finset.inf_empty]; exact le_rfl
  | insert j d _ ih =>
    simp_rw [Finset.inf_insert]
    exact inf (h j) ih

end Afloat
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.ridge

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Coat
open scoped Ac

variable {I D : Type} {M : Machine I}
variable {d : Term I D}
variable [AddCommGroup D] {c : Challenge M d}

namespace KSkiff

variable [Serre.Available.{0}]
variable (s : KSkiff c) (t : Station I)

open ridge

abbrev Rooms (x : Sheet M.N D) :=
  s.office.airRoom t (s.shifted x)

structure Tuned (x : Sheet M.N D) : Prop where
  tight : s.office.Tight t (s.shifted x)
  valid : Receipts.Valid t.U (s.receipts x.box)

structure TunedAll : Prop where
  source (j) : s.Tuned t (c.men j)
  dest (k) : s.Tuned t (c.dest k)
  full : s.Rooms t (d.sheet M) false = ⊤

abbrev pin (x : Sheet M.N D) :=
  s.office.pin t (s.shifted x)

omit [Serre.Available] in
lemma toe (x t') : Footed t.U s.office.ink (fun i => s.limit i x t') :=
  ⟨s.depth, .of_forall fun _ => le_sup_right⟩

variable {s t} {x : Sheet M.N D}

lemma Tuned.floats (h : s.Tuned t x) (k) :
    Afloat t.U s.office.ink (fun i => (s.pin t x i).cut k) (fun i => s.limit i x k) := by
  refine ridge.lift (toe ..) ?_
  rw [pin, h.tight.cut k, ← h.tight.toRules.airClaim_eq k h.valid]
  rw [ridge.cut]
  exact Fuse.cut_mono _ (fun _ => le_sup_left)

lemma Tuned.top (h : s.Tuned t x) (e : s.Rooms t x false = ⊤) :
    ((s.kiosk t).sleeve (s.shifted x)).window.hi = ⊤ := by
  change (s.office.ridgeSq t (s.shifted x)).hi = ⊤
  rw [Office.ridge_hi]
  refine top_unique ((ULPlan.sub_top ..).ge.trans (ridge.lift (s.office.footed ..) ?_))
  rw [h.tight.cut]
  exact le_top.trans e.ge

lemma Tuned.high (h : s.Tuned t x) (e : s.Rooms t x false = ⊤) :
    let q := (s.kiosk t).sleeve (s.shifted x)
    (s.air t).plan.sub q.strip.ambient (fun i => (s.packet i x).q.hi) ≤ q.strip.q.hi := by
  intro q
  rw [q.q_eq, Sq.seq_hi, h.top e, Sq.pull_top, Strip.q]
  exact (ULPlan.sq_hi (s.air t).plan q.base.ambient q.base.obj (fun i => (q.base i).q)).ge

abbrev fenced (s : KSkiff c) (t : Station I) (i : I) :=
  (s.adder i).bilge (s.eye i) (s.load i) (s.port i) (s.mat i)
    (fun j => (s.pin t (c.men j) i).clip.hi)
    (fun k => (s.pin t (c.dest k) i).clip.lo)

lemma TunedAll.trimmed (h : s.TunedAll t) : s.Trimmed t where
  high := (h.source c.captain).high h.full
  low := by
    have a : Afloat t.U s.office.ink (s.mastCut t) (s.fenced t) := Afloat.of_le fun i =>
      Sprig.kernel_le_bilge (s.adder i) ((s.mast t c.men).sprig i)
        ((s.mast t c.dest).sprig i) (s.mat i)
    have b : Afloat t.U s.office.ink (s.fenced t) s.hold := by
      unfold fenced hold Ink.Adder.bilge
      refine Afloat.inf le_rfl (Afloat.inf (Afloat.all _ ?_) (Afloat.all _ ?_))
      · intro j
        apply Afloat.pull
        exact le_trans (Afloat.of_le fun _ => (Pin.hi _).le) ((h.source j).floats false)
      · intro k
        apply Afloat.pull
        exact le_trans (Afloat.of_le fun _ => (Pin.lo _).le) ((h.dest k).floats true)
    exact le_trans a b

end KSkiff
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

end
end

/-! Long-skiff clearance in every pose of interest -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

attribute [local irreducible] Display.Rig.actor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)

namespace Regatta

variable {a} (z : a.Regatta) {G : I → ℝ} (w : a.Wider G)

variable [OpenWater] [HarborCore] (mansion : a.Manor) (h : z.Alert)

include mansion h

private lemma tuned {q} (st : a.Star z.b q) : z.long.Tuned a.old.st q := by
  have k := mansion.key
  have w := k.basic.heading
  refine ⟨mansion.tight (st.lit.valuable rfl w), ?_⟩
  have on := st.marked.toClear.onBook (w.bright st.marked.live).1.nonneg
  exact (z.b.dress_valid (p := q.box) (s := a.old.st) h.fresh _).mpr
    (k.aboard.toFoundation.wealth.padlock_valid on h.bank)

private lemma tunedAll : z.long.TunedAll a.old.st := by
  refine ⟨fun j => z.tuned mansion h (z.men h j), fun j => z.tuned mansion h (h.dest j), ?_⟩
  let q := z.b.ctx.sheet * z.d.sheet a.engine
  have ord : OrdLE a.old.st q.tag.width ⊤ (a.office.duo.hi q.tag.yaw) := by
    rw [show q.tag = z.b.caster.tag + z.d.tag from congrArg (· + z.d.tag) (zero_add _)]
    exact h.tall
  have k := mansion.key
  have u : Valuable a.old.st a.old.head q := h.start.lit.valuable rfl k.basic.heading
  have eco := HarborCore.reckon k.aboard.sail.anchor u.swarm
    (mansion.tight u).toRules.auth
  apply top_unique
  refine le_trans ?_ ((haze.cut_le ..).mpr (eco.order ord))
  exact le_trans (Fuse.cut_top ..).ge ((haze.cut_le ..).mpr eco.top.2)

lemma prevails : z.Prevails := by
  obtain ⟨q,row,ex⟩ := h.continuation
  have load r (w : a.crew r) := Challenge.boats q r z.b.ctx (h.solved _ w) (ex _ w)
  have rig : z.long.Rigged a.old.st q :=
    ⟨fun k j => (z.muster h k j).1, fun j k => row k j,
      load a.home (a.vase.crew_home a.rd a.v)⟩
  intro e spin
  have sail := z.long.sail a.old.st rig (z.tunedAll mansion h).trimmed
    ((a.pmLook e spin).reel a.j U a.rd)
    (load _ (a.vase.crew_watch a.rd a.v (x.ep e spin)))
  exact sail

end Regatta
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
