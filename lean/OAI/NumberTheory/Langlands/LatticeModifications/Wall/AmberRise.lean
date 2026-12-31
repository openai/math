module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberSensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Keyed.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CenterSensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Years
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Travel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Home
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Legible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MarketAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Marks

/-!
# Selection, activation, and specialization in the chamber

Start with winning territories, which are tests on the Stone space.
Clearing at a fixed eon (a finite palette window), on White Badge points the latch
sensor selects **exactly** membership in these territories. Immediate consequences:
stocking any latch with sensors; also a related argument yields Keyed via a
keystone fundamental domain (needed on the geometry side).

Final goal here (`Hatch.song`): at fixed homogeneous degree, use a Mint-issued recipe at a low
year (Hatch) to get a chamber test priced for a winning territory. Crucial quantifier:
the depth of the price is set AFTER the low recipe and low dye (Dab) have been
fixed. Thus we may need to rise and refine several times. Keep `Root` saying
whatever the current script and dye, turning on this lamp will supply a leg from the
original. This happens twice:

* Move to an intermediate city-year above the latch, where we can select
  the Grip (part of the fee) via the Sensor.
  Aim for a deposit, up to further refinement (`Returns`). We can change the baseline
  of the home city here: both recipe validity and deposit are local to one year.
  `Flood` proves this part, factored out as `Tint`. It sees only a voucher at this cell;
  no mention of the input charge, Setting, recipe provenance, Dye, etc is needed.
* Then further move to some later year where the deposit holds.

So finally turn the last lamp on! This transports the low recipe onto
the final rig, AND makes the intermediate Grip price the low winning
territory (the territory doesn't change when picking a finer dye).
Thus we were able to use an unpaid hypothetical chamber cell at the intermediate stage:
paying only at the very end where all constraints are simultaneously satisfied.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Shape _root_.CategoryTheory Lamp Ordnance

variable {R : Roster} {S : Shape R} {D : Setting R} {A : Ordnance S} {a : ℕ} {q : Eon}

lemma Eon.Valid.address_iff (h : q.Valid S a) (i : R.I)
    (p : h.piece i R.home) (z : R.Seal a) :
    (h.address i).app p = (z.peg ≫ bounded.last ..).app () ↔
      h.tip i p = crestTip z :=
  Subtype.ext_iff

lemma Roster.seal_zero [PostmarkAPI R.p R.k R.n R.E]
    (x y : R.Seal 0) : x = y :=
  have seals (z : R.Seal 0) : z.Seal 1 := by
    obtain ⟨j,h⟩ := PostmarkAPI.exists_seal z
    apply h.iff.mpr
    rw [mul_one]
    exact Subgroup.inv_mem _ (J.mem_unit.mpr h.bounded)
  (seals x).unique (seals y)

variable [ReelBase R]

namespace Eon.Valid
variable (h : q.Valid S a) (i : R.I)

abbrev lamp (δ : ℤ) (u : Set D.D) := h.light i (.one δ u)

variable {u : Set D.D} [Subsingleton R.I] [GlowAPI R] [S.RoadAPI]

lemma lamp_win (hu : D.Dab a q.t u) (δ : ℤ)
    {b : Badge S R.home} (w : b.White) (d : D.Stone) (z : R.Seal a) :
    d ∈ D.win δ u z ↔
    ∃ p, palette.Picked ((h.lamp i δ u).pick b.inspector d) p () ∧
         (h.address i).app p = (z.peg ≫ bounded.last ..).app () := by
  simp only [address_iff]
  apply h.win_iff i w
  intro p
  refine ((GlowAPI.shines h i (hu.clear δ)).marks (t:=⊥)
    (Field.toIsField _) (GlowAPI.named h i b) p ()).trans ?_
  exact ⟨fun ⟨j,r,s,t⟩ => ⟨(r.sector _).trans s, j,r,t⟩,
    fun ⟨s,j,r,t⟩ => ⟨j,r,(r.sector _).symm.trans s,t⟩⟩

end Eon.Valid

namespace Shape.Center.Latch.Sensor

variable {T : Trait S} {c : S.Center} {n : ℕ+} {L : c.Latch T n}
    {h : q.Valid S a} {k : L.level ≤ q.l} (v : L.Sensor h k)

/-- Source of color over the Q-model; includes residual (no-win) color. -/
def window : Option (R.Seal a) → Set (L.Qnode h k).space.Pt
  | some z => v.zone z
  | none => (L.Qnode h k).capᶜ

lemma clopen_window : ∀ z, IsClopen (v.window z)
  | some z => v.clopen z
  | none => v.cap.compl

lemma stable_window : ∀ z, (L.Qnode h k).gd.Stable (v.window z)
  | some z => v.stable z
  | none => (L.Qnode h k).stable.compl

lemma window_zero [PostmarkAPI R.p R.k R.n R.E] {h : q.Valid S 0}
    (v : L.Sensor h k) (z : R.Seal 0) :
    v.window (some z) = (L.Qnode h k).cap := by
  rw [← v.union]
  exact (Set.subset_iUnion _ z).antisymm (Set.iUnion_subset fun z' => by
    rw [Roster.seal_zero z' z])

variable [Subsingleton R.I] [GlowAPI R] [S.RoadAPI]

lemma read_window {u : Set D.D} (hu : D.Dab a q.t u) {δ}
    {b : Badge S R.home} (w : b.White) {d : D.Stone} {y : (L.Qnode h k).space R.home}
    (hy : (L.Qview h k).f.app y = (h.lamp c.i δ u).pick b.inspector d)
    (z : Option (R.Seal a)) :
    point y ⊥ ∈ v.window z ↔ d ∈ D.territory δ u z := by
  have iff (z) : point y ⊥ ∈ v.zone z ↔ d ∈ D.win δ u z := by
    rw [v.read,hy,h.lamp_win c.i hu δ w]
  cases z with
  | some z => exact iff z
  | none =>
    simp only [window, Setting.territory, Set.mem_compl_iff, ← v.union, Set.mem_iUnion, iff]

/-- Any activation of a clear home scan supplies a selector. -/
lemma selects {u : Set D.D} (hu : D.Dab a q.t u) {δ}
    {O : Layer S} {r : Reading D O} (l : L.level ≤ O.level)
    (f : O.reed.Map (h.reed c.i Unit))
    (hf : f.Reads r.scan (h.lamp c.i δ u))
    (z : Option (R.Seal a)) :
    L.Selects r l (D.territory δ u z)
      (ptMap (L.cloak.Q.swivel f l k) ⁻¹' v.window z) where
  clopen := (v.clopen_window z).preimage (continuous_ptMap _)
  stable := (v.stable_window z).preimage (L.cloak.Q.swivel_equivariant f _ _).map
  test y b d w e := by
    rw [Set.mem_preimage,ptMap_ratPt]
    apply v.read_window hu w
    change (L.cloak.Q.twist _ _).map.app _ = _
    rw [← comp_app,L.cloak.Q.swivel_map,comp_app,e]
    exact hf b.inspector d

end Shape.Center.Latch.Sensor

lemma Ordnance.Body.reader [ScanAPI R] (b : A.Body)
    (h : q.Valid S a) (i : R.I) (le : A.floor ≤ q.l)
    (δ : ℤ) (u : Set A.D.D) :
    ∃ X : A.Rig, ∃ f : X.O.reed.Map (h.reed i Unit),
      f.Reads X.r.scan (h.lamp i δ u) := by
  have hv := h.reed_valid i Unit
  obtain ⟨X,_,ht⟩ := b.activate (h.lamp i δ u)
    (b.basic ⟨ScanAPI.layer hv,le⟩) hv
  exact ⟨X,_,ht⟩

variable [Subsingleton R.I] [GlowAPI R] [S.RoadAPI] [ScanAPI R]

lemma Ordnance.Body.keyed [WrapAPI R.k] (b : A.Body) : A.Keyed := by
  use A.floor
  intro i q h le U clopen fixed indep full
  obtain ⟨u,hu,rfl⟩ := Setting.dab_fd clopen fixed indep
  obtain ⟨X,f,hf⟩ := b.reader h i le 0 u
  refine ⟨X,(WithTop.coe_le_coe.mp f.eqv.le),Key.provide full X f.f ?_⟩
  intro w d hu' white
  obtain ⟨z,hz⟩ := white.name h i
  refine ⟨z,hz,?_⟩
  change palette.Picked (f.f.app (X.r.scan.pick w.inspector d)) _ _
  rw [hf]
  exact (GlowAPI.shines h i (hu.clear 0) (Field.toIsField _) w z hz d () ⊥).mpr
    ⟨white.pitch _,hu'⟩

lemma Shape.Center.Latch.stocked [R.Valid] [PostmarkAPI R.p R.k R.n R.E]
    {T : Trait S} {c : S.Center} {n : ℕ+} (L : c.Latch T n)
    (sensors : ∀ {q : Eon} (h : q.Valid S 0) (k : L.level ≤ q.l),
      Nonempty (L.Sensor h k))
    (b : A.Body) (p : A.D.Portrait) : L.Stocked A := by
  obtain ⟨⟨q,h,le⟩⟩ := (inferInstance : Nonempty (Years S 0 (max L.level A.floor)))
  obtain ⟨ll,la⟩ := max_le_iff.mp le
  obtain ⟨v⟩ := sensors h ll
  let z : R.Seal 0 := Postmark.std ..
  intro U coin
  obtain ⟨u,hu,rfl⟩ := coin.dab p c.i q.t z
  obtain ⟨X,f,hf⟩ := b.reader h c.i la 0 u
  have l : L.level ≤ X.O.level := ll.trans (WithTop.coe_le_coe.mp f.eqv.le)
  exact ⟨X,l,_,v.selects hu l f hf (some z)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

open AG Space _root_.CategoryTheory Lamp Ordnance

variable {R : Roster} [ReelBase R] {S : Shape R} {c : S.Center} {A : Ordnance S}
    {n : ℕ+} (L : c.Latch A.T n) {q : Eon} {a : ℕ}
    {h : q.Valid S a} {k : L.level ≤ q.l}

/-- Pull back a Q-zone to the dry (actual layer) version of the eon. -/
def dryQ (W : Set (L.Qnode h k).space.Pt) :=
  ptMap (L.cloak.Q.swivel (.down (h.reed c.i Unit)) k k) ⁻¹' W

variable {X : A.Cell (h.reed c.i Unit).layer} (x : X.Over L.M)

abbrev Grip (W : Set (L.Qnode h k).space.Pt) := L.cloak.Handle x (L.dryQ W)

variable {L}

lemma dryQ_clopen {W : Set (L.Qnode h k).space.Pt} (hw : IsClopen W) :
    IsClopen (L.dryQ W) := hw.preimage (continuous_ptMap _)

lemma dryQ_stable {W : Set (L.Qnode h k).space.Pt} (hw : (L.Qnode h k).gd.Stable W) :
    (L.cloak.Q.twist (h.reed c.i Unit).layer.reed k).gd.Stable (L.dryQ W) :=
  hw.preimage (L.cloak.Q.swivel_equivariant _ _ _).map

lemma Sensor.grip (v : L.Sensor h k) (b : A.Body) (z) :
    Nonempty (L.Grip x (v.window z)) :=
  L.cloak.handle_exists x b (dryQ_clopen (v.clopen_window z)) (dryQ_stable (v.stable_window z))

variable [Subsingleton R.I] [GlowAPI R] [S.RoadAPI] {x}

set_option backward.isDefEq.respectTransparency.types false in
lemma Sensor.priced (v : L.Sensor h k) {z} (g : L.Grip x (v.window z))
    {u} (hu : A.D.Dab a q.t u) {δ} (coin : A.D.Coin (A.D.territory δ u z))
    {Y : A.Rig} {f : X.Arrow Y.cell} (turn : Turns (h.lamp c.i δ u) f) :
    L.Priced (A.D.territory δ u z) Y (f.transplant.fee g.fee) := by
  refine ⟨coin, x.trans f, _, g.up f, ⟨?_,?_,?_⟩, g.up_fee f⟩
  · exact (dryQ_clopen (v.clopen_window z)).preimage (continuous_ptMap _)
  · exact (dryQ_stable (v.stable_window z)).preimage (L.cloak.Q.swivel_equivariant _ _ _).map
  · intro y b d w e
    rw [dryQ,Set.mem_preimage,Set.mem_preimage,ptMap_ratPt,ptMap_ratPt]
    apply v.read_window hu w
    change (L.cloak.Q.twist _ _).map.app _ = _
    rw [← comp_app,L.cloak.Q.swivel_map,comp_app,
      ← comp_app _ _ y,L.cloak.Q.swivel_map,comp_app,e]
    exact turn b.inspector d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

/-!
# Activation after refinement
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape Lab Lamp Ordnance

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S} {a : ℕ} {q r : Eon}
    {h : q.Valid S a} {h' : r.Valid S a} {i : R.I}
    {X : A.Cell (h.reed i Unit).layer} {Y : A.Cell (h'.reed i Unit).layer}
    {σ : Type} [Finite σ] {d : Dial S σ}

namespace Ordnance

lemma Turns.lower [Subsingleton R.I] [GlowAPI R]
    {Z : A.Rig} {δ b c} {g : Y.Arrow Z.cell} {f : X.Arrow Y}
    (turn : Turns (h'.lamp i δ c) g)
    {e} (track : f.Tracks (h.down h' e i Unit))
    (dab : A.D.Dab a q.t b) (drop : A.D.Drop a q.t b r.t c) :
    Turns (h.lamp i δ b) (f.trans g) :=
  track.turns
    (down_reads h h' e i (dab.clear _) (drop.child.clear _) (drop.reads _))
    turn

namespace Dais
variable (H : A.Dais d)

/-- A leaf is covered by the current counter/script whenever
the home scan with this one-dye is turned on. -/
def Root (l : A.Leaf σ) (s : (H.Q X).desk.Script) (δ : ℤ) (b : Set A.D.D) :=
  ∀ ⦃Z : A.Rig⦄ (f : X.Arrow Z.cell), Turns (h.lamp i δ b) f →
    ∃ a, ∃ k : l.val.Leg ((A.alcove d).quote Z a) Eq LinearMap.id,
      k.hom.script l.script = (H.hom f).script s

lemma Root.rise [Subsingleton R.I] [GlowAPI R] {H : A.Dais d}
    {l : A.Leaf σ} {s : (H.Q X).desk.Script} {δ b c}
    (rt : H.Root l s δ b)
    {f : X.Arrow Y} {e} (track : f.Tracks (h.down h' e i Unit))
    (dab : A.D.Dab a q.t b) (drop : A.D.Drop a q.t b r.t c) :
    H.Root l ((H.hom f).script s) δ c := by
  intro Z g turn
  obtain ⟨a,k,hk⟩ := rt _ (turn.lower track dab drop)
  rw [H.hom_trans,Desk.Hom.script_comp] at hk
  exact ⟨a,k,hk⟩

/-- The deposit can be fulfilled after refinement in the home city. -/
def Returns (p : Regalia S.Panel) (u : S.Panel → σ → ℝ)
    (maker : Prop) (n : ℕ+) (s : (H.Q X).desk.Script) (fee : VDivR X.farm.param) :=
  ∃ r : Eon, ∃ h' : r.Valid S a, ∃ e : q ≤ r,
    ∃ Y : A.Cell (h'.reed i Unit).layer, ∃ f : X.Arrow Y,
      f.Tracks (h.down h' e i Unit) ∧ H.Travel p u maker n s fee f

variable {H} {p : Regalia S.Panel} {u : S.Panel → σ → ℝ} {maker : Prop} {n : ℕ+}
    [R.Valid] [Subsingleton R.I] [GlowAPI R] [ScanAPI R]

lemma Returns.activate {s : (H.Q X).desk.Script} {fee}
    (t : H.Returns p u maker n s fee)
    (portrait : A.D.Portrait) {b} (dab : A.D.Dab a q.t b) (δ) :
    ∃ Z : A.Rig, ∃ f : X.Arrow Z.cell,
      Turns (h.lamp i δ b) f ∧ H.Travel p u maker n s fee f := by
  obtain ⟨r,h',e,Y,f,track,t⟩ := t
  obtain ⟨c,drop⟩ := dab.drop portrait (show q.t ≤ r.t from e.1)
  obtain ⟨Z,g,turn⟩ := H.body.activate (h'.lamp i δ c) Y (h'.reed_valid _ _)
  exact ⟨Z,_,turn.lower track dab drop,t.up g⟩

lemma Returns.song [PlateauAPI R] [S.RoadAPI]
    {c : S.Center} {K : c.Chronicle} (L : c.Latch A.T n)
    (kl : K.Listed A.T n) (kl' : K.latch _ _ kl = L)
    (tr : K.market.Trade A () n) (portrait : A.D.Portrait)
    {X : A.Cell (h.reed c.i Unit).layer} (x : X.Over L.M)
    {s : (H.Q X).desk.Script} {δ b} {l : A.Leaf σ}
    (rt : H.Root l s δ b) (dab : A.D.Dab a q.t b)
    {z : Option (R.Seal a)} (coin : A.D.Coin (A.D.territory δ b z))
    {k} (v : L.Sensor h k) (g : L.Grip x (v.window z))
    (t : H.Returns p u maker n s g.fee) :
    K.market.Song () n u (A.D.territory δ b z) p maker 1 (l.verse d) := by
  obtain ⟨Z,f,turn,travel⟩ := t.activate portrait dab δ
  obtain ⟨_,k,hk⟩ := rt f turn
  apply Brocade.Song.of_travel tr H l k travel _ hk
  rw [K.prices n kl,kl']
  exact v.priced g dab coin turn

end Dais
end Ordnance

lemma WT.Post.Recipe.root
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [Subsingleton R.I] [HomeAPI R]
    (H : A.Dais d) {j ξ} (r : (homePost A d h i Unit).Recipe j ξ X) (δ b) :
    H.Root (r.offer.leaf δ b) (X:=X) r.script δ b := by
  intro Z f turn
  obtain ⟨k,hk⟩ := home_walk H.body H.valid turn
  have e : k.hom = H.hom f := by
    unfold Quote.Leg.hom Dais.hom
    congr 1
  exact ⟨_,k,congrArg (·.script r.script) e⟩

abbrev Years.here {l} (x : Years S a l) : x.1.Valid S a := x.2.1
abbrev Years.station {l} (x : Years S a l) (i : R.I) := (x.here.reed i Unit).layer

namespace Ordnance.Dais

open Mint

abbrev city (_ : A.Dais d) (i : R.I) (a l : ℕ) := homeCity A d i a l Unit

variable {l : ℕ} {x y : Years S a l} (H : A.Dais d)

abbrev stop (X : A.Cell (x.station i)) : (H.city i a l).battalion.I := ⟨x,X⟩

abbrev Stroll (X : A.Cell (x.station i)) (Y : A.Cell (y.station i)) :=
  (H.city i a l).Move (a:=x) (b:=y) X Y

variable [(H.city i a l).Flourishes] {X : A.Cell (x.station i)} {Y : A.Cell (y.station i)}

variable {H}

/-- All moves in the home city match actual arrows of the chamber. -/
lemma matchStroll (m : H.Stroll X Y) :
    ∃ f : X.Arrow Y, f.Tracks (x.here.down y.here m.le i Unit) ∧
      m.ref = f.transplant ∧ m.hom = H.hom f := by
  obtain ⟨_,f,t,p⟩ := home_tracks A d i Unit m
  refine ⟨f,t,p.symm,?_⟩
  have s : m.ref.toMap = H.step f := by rw [← p]; rfl
  unfold Counter.Battalion.Move.hom hom
  congr 1

lemma Root.stroll [Subsingleton R.I] [GlowAPI R]
    {l' : A.Leaf σ} {s : (H.Q X).desk.Script} {δ b c}
    (rt : H.Root l' s δ b) (m : H.Stroll X Y)
    (dab : A.D.Dab a x.val.t b) (drop : A.D.Drop a x.val.t b y.val.t c) :
    H.Root l' (X:=Y) (m.script s) δ c := by
  obtain ⟨f,t,-,e⟩ := matchStroll m
  erw [Counter.Battalion.Move.script,e]
  exact rt.rise t dab drop

lemma returns {p u maker n} {s : (H.Q X).desk.Script} {fee}
    (late : Counter.Battalion.LaterDeposit (H.stop X) s p u maker n fee) :
    H.Returns p u maker n s fee := by
  obtain ⟨⟨y,Y⟩,m,late⟩ := late
  change H.Stroll X (y:=y) Y at m
  obtain ⟨f,t,eq,e⟩ := matchStroll m
  erw [eq,Counter.Battalion.Move.script,e] at late
  exact ⟨_,_,_,Y,f,t,late f.scalar⟩

variable (H)

omit [Finite σ] in
lemma over {c : S.Center} {n} (L : c.Latch A.T n) (loose : L.M.Loose A.N)
    (X : A.Cell (x.station i)) :
    ∃ y : Years S a l, ∃ Y : A.Cell (y.station i),
      Nonempty (H.Stroll X Y) ∧ Nonempty (Y.Over L.M) := by
  obtain ⟨x',-,-,hl⟩ := (Years.eventually_large (S:=S) (a:=a) (l:=l) L.level).exists
  obtain ⟨y,e,Y,⟨m⟩⟩ :=
    City.Flourishes.advance (C:=H.city i a l) (a:=x) X x'
  change A.Cell (y.station i) at Y
  have le : L.level ≤ (y.station i).level := hl.trans (WithTop.coe_le_coe.mp (Eon.l_le e))
  obtain ⟨Z,⟨z⟩⟩ := Cell.exists_over H.body Y.holds le L.pol loose
  obtain ⟨W,hy,hz⟩ := H.body.upper Y Z
  obtain ⟨f,hf⟩ := Cell.le_iff.mp hy
  obtain ⟨g,-⟩ := Cell.le_iff.mp hz
  let m' : H.Stroll Y W := homeStay A d i Unit f hf
  exact ⟨y,W,⟨m'.comp m⟩,⟨z.trans g⟩⟩

end Ordnance.Dais
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dais

open AG Shape Lamp Mint

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelLegend R]
    {σ : Type} [Finite σ] {d : Dial S σ} (H : A.Dais d)

/-- An issued chamber recipe at some framed year. -/
structure Hatch (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) {a} (ξ : S.Scroll i a) where
  floor : ℕ
  high : A.floor ≤ floor
  bright : S.Bright floor
  year : Years S a floor
  frame : 2 * a < year.val.t
  cell : A.Cell (year.station i)
  recipe : (homePost A d year.here i Unit).Recipe j (year.here.legend i e ξ) cell
  wealthy : (H.city i a floor).Wealthy

lemma hatch [EAPI R.k] [Subsingleton R.I] [HomeAPI R] [ReelWarm R] [CrownAPI S]
    [ReelLegible R] [MarketAPI.{1} R]
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) {a} (ξ : S.Scroll i a) :
    Nonempty (H.Hatch i j e ξ) := by
  obtain ⟨l,bright,high⟩ := (S.eventually_bright.and (Filter.eventually_ge_atTop A.floor)).exists
  obtain ⟨wealthy,gates,-⟩ := HomeAPI.city H.body H.valid i a high bright Unit
  have : (H.city i a l).Wealthy := wealthy
  obtain ⟨x,xt,-,-⟩ :=
    (Years.eventually_large (S:=S) (a:=a) (l:=l) (2*a+1)).exists
  have m := (H.city i a l).market (ReelWarm.shape i a bright Unit)
  obtain ⟨y,le,Y,s,v⟩ := m.issue gates j
    (fun x => x.here.legend i e ξ)
    (fun {x y} le => by
      rw [← ((S.reel i a l Unit).strict le).pull_eq]
      exact x.here.legend_step y.here le i e ξ)
    x
  exact ⟨l,high,bright,y,Nat.lt_of_lt_of_le xt le.1,Y,
    ⟨(H.city i a l).healthy Y, s,v⟩,wealthy⟩

variable {c : S.Center} {a : ℕ} {n : ℕ+}

/-- Return via a grip when the current script carries the specified legend. -/
def Tint (L : c.Latch A.T n) (j : ℕ) (e : c.profile.Aux → ℕ) (ξ : S.Scroll c.i a)
    (p : Regalia S.Panel) (maker : Prop) (u : S.Panel → σ → ℝ)
    (z : Option (R.Seal a)) :=
  ∀ ⦃l : ℕ⦄ [(H.city c.i a l).Wealthy] {x : Years S a l} {X : A.Cell (x.station c.i)}
    (over : X.Over L.M) {s : (H.Q X).desk.Script},
    S.Bright l → L.level ≤ l →
    (H.city c.i a l).Voucher (a:=x) X s j (x.here.legend c.i e ξ) →
      ∃ v : L.Sensor x.here over.le, ∃ g : L.Grip over (v.window z),
        H.Returns p u maker n s g.fee

variable {H}
abbrev Hatch.offer {i : R.I} {j e} {ξ : S.Scroll i a} (w : H.Hatch i j e ξ) :=
  w.recipe.offer

/-- The bare market supports the chosen latch. -/
structure Bazaar (K : c.Chronicle) (L : c.Latch A.T n) : Prop where
  listed : K.Listed A.T n
  eq : K.latch _ _ listed = L
  loose : L.M.Loose A.N
  trade : K.market.Trade A () n

variable [Subsingleton R.I] [HomeAPI R] [ReelLegible R] [CarryAPI R.toGround]
    [R.Valid] [PostmarkAPI R.p R.k R.n R.E] [S.RoadAPI]

lemma Hatch.song {j e} {ξ : S.Scroll c.i a} (w : H.Hatch c.i j e ξ)
    {K : c.Chronicle} {L : c.Latch A.T n} (m : Bazaar K L)
    (portrait : A.D.Portrait) {b} (dab : A.D.Dab a w.year.1.t b)
    {δ} {z : Option (R.Seal a)} (coin : A.D.Coin (A.D.territory δ b z))
    {p maker u} (t : H.Tint L j e ξ p maker u z) :
    K.market.Song () n u (A.D.territory δ b z) p maker 1 ((w.offer.leaf δ b).verse d) := by
  have := w.wealthy
  obtain ⟨y,Y,⟨f⟩,⟨o⟩⟩ := H.over L m.loose w.cell
  have vc := f.carry (show (H.city c.i a w.floor).Voucher (a:=w.year)
    w.cell w.recipe.script j (w.year.here.legend c.i e ξ) from w.recipe.voucher)
  have eq : ((S.reel c.i a w.floor Unit).step f.le).pull
      (w.year.here.legend c.i e ξ) = y.here.legend c.i e ξ :=
    w.year.here.legend_step y.here f.le _ _ _
  rw [eq] at vc
  let y' : Years S a y.1.l := ⟨y.1,y.here,le_rfl⟩
  have bright := w.bright.mono y.2.2
  have : (H.city c.i a y.1.l).Wealthy :=
    (HomeAPI.city H.body H.valid c.i a (w.high.trans y.2.2) bright Unit).1
  obtain ⟨v,g,ret⟩ := t (x:=y') o bright o.le vc
  obtain ⟨b',drop⟩ := dab.drop portrait (show w.year.1.t ≤ y.1.t from f.le.1)
  have rt := (w.recipe.root H δ b).stroll f dab drop
  rw [← drop.territory_eq c.i w.frame] at coin ⊢
  let : ScanAPI R := HomeAPI.scan
  let : PlateauAPI R := HomeAPI.plateau
  exact ret.song L m.listed m.eq m.trade portrait o rt drop.child coin v g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dais
