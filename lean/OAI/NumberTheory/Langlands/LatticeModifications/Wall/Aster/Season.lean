module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars.Constellation
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import Mathlib.Order.Filter.Germ.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Swatch

/-!
# Season filter

For Aster. A germ-friendly way to assert finite support enlargement
by eventually activated caps on rigs. And to test linear relations
of WK with arbitrary coefficients against that common support.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open AG Space Mint Ordnance Filter Set Stars Setting Plaques

variable {R : Roster} {S : Shape R} {N : Ordnance S}
variable {i : R.I} {a : ℕ} {α : Type} {Y : N.Rig}

public abbrev Year (N : Ordnance S) (a : ℕ) := Years S a N.floor

namespace Year

variable (q : Year N a)
public abbrev yes := q.property.1
public abbrev lock := R.keystone q.val.t
public abbrev Accept (x : N.D.Dye α) : Prop := x.Ok q.lock (R.border a)
public abbrev Sel (i : R.I) (Y : N.Rig) (α : Type) :=
  Y.O.reed.Map (q.yes.reed i α)
end Year

section season

public structure Ask (N : Ordnance S) where
  a : ℕ
  q : Year N a
  x : N.D.Dye Unit
  ok : q.Accept x

public structure Label (Y : N.Rig) where
  seat : Seat (rig Y)
  test : seat.node.K →ₗ[ℚ] ℂ

public abbrev Labeled (N : Ordnance S) := Σ Y : N.Rig, Label Y

variable [ReelBase R]

@[expose] public def Sees (Y : N.Rig) (s : Seat (rig Y)) (q : Year N a) (i : R.I) (x : N.D.Dye α) : Prop :=
  ∃ u : q.Sel i Y α, u.Reads Y.r.scan (q.yes.light i x) ∧ cap (small Y u) ⊆ s.cap


@[expose] public def Serves (Y : N.Rig) (s : Seat (rig Y)) (i : R.I) (l : Finset (Ask N)) : Prop :=
  ∀ e ∈ l, Sees Y s e.q i e.x

open Classical in
@[expose] public def season (N : Ordnance S) (i : R.I) : Filter (Labeled N) where
  sets := { P | ∃ l, ∀ᶠ Y in atTop, ∀ t : Label Y, Serves Y t.seat i l → Sigma.mk Y t ∈ P }
  univ_sets := ⟨∅, Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨l,h⟩ g
    exact ⟨l,h.mono fun _ k t v => g (k t v)⟩
  inter_sets := by
    rintro _ _ ⟨l,h⟩ ⟨k,g⟩
    exact ⟨l ∪ k, (h.and g).mono fun _ ⟨m,n⟩ t v =>
      ⟨m t (fun e he => v e (Finset.mem_union_left _ he)),
       n t (fun e he => v e (Finset.mem_union_right _ he))⟩⟩

public abbrev Ledger (N : Ordnance S) (i : R.I) := Germ (season N i) ℂ

public lemma later {P : N.Rig → Prop} (h : ∀ᶠ Y in atTop, P Y) :
    ∀ᶠ z in season N i, P z.1 := ⟨∅, h.mono fun _ h _ _ => h⟩

private lemma sees_unit (e : Ask N) :
    ∀ᶠ z in season N i, Sees z.1 z.2.seat e.q i e.x :=
  ⟨{e}, Eventually.of_forall fun _ _ h => h e (by simp)⟩

variable [ScanAPI R] [Finite α]

public lemma sel (b : N.Body) (q : Year N a) (i : R.I) (x : N.D.Dye α) :
    ∀ᶠ Y : N.Rig in atTop, ∃ u : q.Sel i Y α, u.Reads Y.r.scan (q.yes.light i x) := by
  have v := q.yes.reed_valid i α
  obtain ⟨X,a,m⟩ := b.activate (q.yes.light i x) (b.basic ⟨ScanAPI.layer v,q.property.2⟩) v
  filter_upwards [eventually_ge_atTop X] with Y hy
  obtain ⟨g⟩ := hy
  have h : g.map.layer.reed.Reads Y.r.scan X.r.scan := g.reads
  exact ⟨_,h.trans m⟩

public lemma sel_unique {q : Year N a} {u v : q.Sel i Y α}
    {p} (m : u.Reads Y.r.scan p) (n : v.Reads Y.r.scan p) : u = v :=
  ScanAPI.unique (X := Y.screen) Y.cell.holds.valid (q.yes.reed_valid i α) m n

/-- Genuine finite support enlargement. -/
public lemma serves (b : N.Body) (l : Finset (Ask N)) (i : R.I) :
    ∀ᶠ Y : N.Rig in atTop, ∃ s : Seat (rig Y), Serves Y s i l ∧
      ∃ u : ∀ e : l, e.val.q.Sel i Y Unit,
        (∀ e, (u e).Reads Y.r.scan (e.val.q.yes.light i e.val.x)) ∧
        s.cap = ⋃ e, cap (small Y (u e)) := by
  filter_upwards [eventually_all.mpr fun e : l => sel b e.val.q i e.val.x] with Y h
  choose u law using h
  let t e := box (small Y (u e))
  let s : Seat (rig Y) :=
    ⟨_, isClosed_iUnion_of_finite fun e => (t e).closed,
     .iUnion fun e => (t e).stable⟩
  exact ⟨s,fun e he => ⟨_,law ⟨e,he⟩,subset_iUnion (fun e => (t e).cap) ⟨e,he⟩⟩,u,law,rfl⟩

end season

section shade
variable [ReelBase R] [Subsingleton R.I] [Lamp.GlowAPI R] {q : Year N a}
  [Finite α] {β : Type} [Finite β]

public lemma fold_reads {x : N.D.Dye α} {y : N.D.Dye β}
    (mx : q.Accept x) (my : q.Accept y)
    (c : β → Option α) (h : y.Reads 1 0 c x q.lock) :
    (q.yes.fold i c).Reads (q.yes.light i y) (q.yes.light i x) :=
  Lamp.GlowAPI.echo
    (show q.yes.Echoes q.yes i 1 c (q.yes.fold i c) from
      fun _ _ ht p z _ => q.yes.link_fold i c ht p z)
    mx.clear my.clear (by rwa [Pi.one_apply, R.pitch_one])

private abbrev all : α → Option Unit := fun _ => some ()

omit [Subsingleton R.I] [Lamp.GlowAPI R] in
private lemma less (v : q.Sel i Y α) :
    cap (small Y v) ⊆ cap (small Y (v.trans (q.yes.fold i all))) := by
  refine palette.preimage_cap_subset _ fun A hA y z c p e => ?_
  rw [cap, mem_preimage, ptMap_point]
  apply palette.Picked.cap (z := z) (a := ())
  exact (q.yes.picked_fold i all hA _ z ()).mpr ⟨c,p,rfl⟩

public lemma sees [ScanAPI R] (b : N.Body) {x : N.D.Dye α} (m : q.Accept x) :
    ∀ᶠ z in season N i, Sees z.1 z.2.seat q i x := by
  let c := ⋃ j, x.cut j
  let d := Dye.one x.mass c
  have md : q.Accept d := Dye.ok_one _ m.total
  have h : x.Reads 1 0 all d q.lock := by
    refine ⟨(add_zero _).symm,?_⟩
    have e : c = flood q.lock c :=
      (subset_flood _ _).antisymm (m.total.fixed.flood_sub Subset.rfl)
    rintro ⟨⟩
    simpa [all,d,Dye.one,c] using e
  filter_upwards [sees_unit (i:=i) ⟨a,q,d,md⟩, later (sel b q i x)]
  rintro z ⟨u,mu,sub⟩ ⟨v,mv⟩
  obtain rfl := sel_unique mu (mv.trans (fold_reads md m all h))
  exact ⟨v,mv,(less v).trans sub⟩

end shade

section raw
variable [ReelBase R] [Finite α]

namespace Year

variable (q : Year N a) (i : R.I)

public abbrev node (α : Type) [Finite α] := q.yes.node i α

open Classical in
@[expose] public def spot (x : N.D.Dye α) (z : Labeled N) : (q.node i α).K →ₗ[ℚ] ℂ :=
  if h : Sees z.1 z.2.seat q i x then
    z.2.test.comp (bill z.2.seat (small z.1 h.choose) h.choose_spec.2).kPull
  else 0

@[expose] public def hear (x : N.D.Dye α) : (q.node i α).K →ₗ[ℚ] Ledger N i where
  toFun w := (fun z => q.spot i x z w : _ → ℂ)
  map_add' _ _ := Germ.coe_eq.mpr (Eventually.of_forall fun z => map_add (q.spot i x z) _ _)
  map_smul' _ _ := Germ.coe_eq.mpr (Eventually.of_forall fun z => map_smul (q.spot i x z) _ _)

variable {q i} [ScanAPI R] {x : N.D.Dye α}

public lemma spot_eq (z : Labeled N) {u : q.Sel i z.1 α}
    (m : u.Reads z.1.r.scan (q.yes.light i x))
    (sub : cap (small z.1 u) ⊆ z.2.seat.cap) :
    q.spot i x z = z.2.test.comp (bill z.2.seat (small z.1 u) sub).kPull := by
  have e : Sees z.1 z.2.seat q i x := ⟨u,m,sub⟩
  obtain rfl := sel_unique m e.choose_spec.1
  exact dite_eq_left e

variable [Subsingleton R.I] [Lamp.GlowAPI R] (body : N.Body)
include body

public lemma hear_eq_scan {y : N.D.Dye α} (m : q.Accept x)
    (h : q.yes.light i x = q.yes.light i y) :
    q.hear i x = q.hear i y := by
  refine LinearMap.ext fun _ => Germ.coe_eq.mpr ?_
  filter_upwards [sees (i:=i) body m]
  rintro z ⟨u,mu,sub⟩
  have mv : u.Reads z.1.r.scan (q.yes.light i y) := h ▸ mu
  exact DFunLike.congr_fun ((spot_eq z mu sub).trans (spot_eq z mv sub).symm) _

public lemma hear_pull {b : ℕ} {t : Year N b} {β : Type} [Finite β] {y : N.D.Dye β}
    (my : t.Accept y)
    (g : (t.yes.reed i β).Map (q.yes.reed i α))
    (reads : g.Reads (t.yes.light i y) (q.yes.light i x))
    (le : cap g ⊆ (band t.yes i β).cap) (w : (q.node i α).K) :
    q.hear i x w = t.hear i y ((bill _ g le).kPull w) := by
  refine Germ.coe_eq.mpr ?_
  filter_upwards [sees (i:=i) body my]
  rintro z ⟨u,mu,sub⟩
  let p := bill z.2.seat (small z.1 u) sub
  let r := bill _ g le
  let f := p.trans r
  have e : bill z.2.seat (small z.1 (u.trans g)) f.sub = f :=
    Seat.trans _ (band t.yes i β) (band q.yes i α) (small z.1 u) g sub le f.sub
  rw [spot_eq z (mu.trans reads) f.sub,e,spot_eq z mu sub]
  exact congrArg z.2.test (WK.pullG_trans p.map r.map p.sub r.sub f.sub w)

public lemma hear_step {t : Year N a} (le : q ≤ t)
    {y : N.D.Dye α} (mx : q.Accept x) (my : t.Accept y)
    (m : y.Reads 1 0 some x q.lock) (w : (q.node i α).K) :
    q.hear i x w = t.hear i y ((q.yes.step t.yes le i α).kPull w) :=
  hear_pull body my _
    (Lamp.down_reads q.yes t.yes le i mx.clear my.clear m)
    (q.yes.down_band t.yes le i α).subset w

end Year
end raw
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
