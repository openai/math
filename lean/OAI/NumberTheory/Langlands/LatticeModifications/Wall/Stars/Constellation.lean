module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars.Fusion
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Annual
public import OAI.NumberTheory.Langlands.AG.Wrap

/-!
# Stars on rigs

A specialization of Fusion, aimed at verifying the literal
Haar meaning of measured pulls.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars

open _root_.CategoryTheory AG Space Mint Lamp Ordnance Filter Set

variable {R : Roster} {S : Shape R} {N : Ordnance S}
variable {A : R.Alg} {α σ : Type} {Y : N.Rig} {s t : Reed S}

section locus
variable {U : Set t.Y.Pt} (e : t.act.gd.Stable U)

def openAct (e : t.act.gd.Stable U) : Reframe t.level (S.zeroInput (locus U)) where
  act g y h := ⟨t.act.act g y.1 h, fun p => (e (point ⟨y.1,g,h⟩ p)).mp (y.property p)⟩
  app_act _ _ _ := rfl
  map_act _ _ _ _ := Subtype.ext (t.act.map_act ..)
  act_one _ := Subtype.ext (t.act.act_one _)
  act_mul _ _ _ a b := Subtype.ext (t.act.act_mul _ _ _ a b)

lemma openEquiv : (openAct e).Equivariant t.act (locus.incl _) :=
  Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl)

/-- Invariant open restriction. -/
abbrev onOpen (e : t.act.gd.Stable U) : Reed S :=
  ⟨_,_,_,_,(openEquiv e).trans t.e⟩

def openMap : (onOpen e).Map t :=
  ⟨_,openEquiv e,fun _ => (S.forget_refl _).symm⟩

lemma open_range : range (ptMap (openMap e).f) ⊆ U :=
  range_subset_iff.mpr locus.mem
end locus

section pair

abbrev hook (s : Reed S) : Lug S s.level :=
  ⟨_,_,_,_,s.e⟩

/-- Fiber product of two reeds over the atlas of lower level. -/
abbrev pair (s t : Reed S) (le : s.level ≤ t.level) : Reed S :=
  ⟨_,_,_,_, ((hook s).twist t le).equivariant.trans t.e⟩

variable (le : s.level ≤ t.level)

def north : (pair s t le).Map s :=
  ⟨_, (hook s).twist_equivariant le, fun y => y.property⟩

def east : (pair s t le).Map t :=
  ⟨_, ((hook s).twist t le).equivariant, fun _ => (S.forget_refl _).symm⟩

lemma isPb :
    IsPullback (north le).f (east le).f s.base (t.focus le) :=
  (hook s).twist_pullback le
end pair

section special

abbrev rig (Y : N.Rig) : Reed S :=
  ⟨_,_,_,_, Y.M.special.equivariant.trans Y.O.equivariant_spBase⟩

def sprout (Y : N.Rig) : (rig Y).Map Y.O.reed :=
  ⟨_, Y.M.special.equivariant, fun _ => (S.forget_refl _).symm⟩

/-- Actual map from the special fiber of a rig, given selector. -/
abbrev small (Y : N.Rig) (u : Y.O.reed.Map t) : (rig Y).Map t :=
  (sprout Y).trans u

/-- Selector given activation arrow. -/
abbrev select {X : N.Cell t.layer} (a : X.Arrow Y.cell) : Y.O.reed.Map t :=
  a.layer.reed.trans (.down t)
end special

variable {a b : ℕ} {l H : Eon} {lo : l.Valid S a} {hi : H.Valid S b} {i : R.I}

variable [ReelBase R]

section issuer
variable [Finite α] (E : N.Edition σ)

/-- Ray as window on rig. -/
def scope (E : N.Edition σ) (u : (rig Y).Map (lo.reed i α)) :
    Window (lo.node i α) (E.q Y.cell) :=
  ⟨_,u.eqv.map⟩

def pact (E : N.Edition σ) (u : Y.O.reed.Map (lo.reed i α)) :
    Window (lo.node i α) (E.q Y.cell) :=
  scope E (small Y u)

private lemma w_eq (u : (rig Y).Map (lo.reed i α)) {f : (rig Y).Y ⟶ (lo.reed i α).Y}
    (e : (rig Y).act.Equivariant (lo.reed i α).act f)
    (h : u.f = f) : scope E u = ⟨_,e.map⟩ := by
  subst f; rfl

/-- Loaded price credentials look through this very picker map. -/
lemma pact_select {τ : Type} (d : Dial S τ)
    {X : N.Cell (lo.layer i α)} (a : X.Arrow Y.cell) :
    pact E (Y := Y) (select a) =
      ⟨_, a.transplant.map.trans ((homeStreet N d lo i α).win X).map⟩ := by
  let e := a.special.equivariant
  let f := X.M.special.equivariant
  let g := (lo.reed i α).openDry_equivariant
  change scope E _ = ⟨_, e.map.trans (f.map.trans g.map)⟩
  rw [← f.gd_trans g, ← e.gd_trans (f.trans g)]
  exact w_eq E _ _ (by rw [← Category.assoc, a.special.over]; rfl)

abbrev box (u : t.Map (lo.reed i α)) : Seat t :=
  ⟨cap u, (lo.band_closed i α).preimage (continuous_ptMap u.f),
    (lo.band_stable i α).preimage u.eqv.map⟩

abbrev stip (s : Seat t) (g : t.Map (rig Y)) (u : (rig Y).Map (lo.reed i α))
    (le : cap (g.trans u) ⊆ s.cap) : s.node.Map (scope E u).view :=
  s.map (box u) g fun x h => le (by simpa [cap, Reed.Map.trans] using h)

lemma bill_scope (s : Seat t) (g : t.Map (rig Y)) (u : (rig Y).Map (lo.reed i α))
    (le : cap (g.trans u) ⊆ s.cap) :
    bill s (g.trans u) le = (stip E s g u le).trans (scope E u).gaze :=
  Seat.trans s (box u) (band ..) g u (stip E s g u le).sub subset_rfl le

end issuer


section constellations

abbrev chart (Y : N.Rig) (i : R.I) (hi : H.Valid S b) (le : Y.O.level ≤ H.l) :=
  pair (rig Y) (hi.reed i Unit) le

variable {r : ℕ} {le : Y.O.level ≤ H.l}

def Visit (Y : N.Rig) [PerfectRing A R.p] (d : N.D.Stone) (x : Badge S A)
    (y : (rig Y).Y A) : Prop :=
  Y.M.special.map.app y = Y.r.pick x.inspector d

def Beacon (Y : N.Rig) (r : ℕ) [PerfectRing A R.p] (d : N.D.Stone)
    (x : Badge S A) {le : Y.O.level ≤ H.l} (z : (chart Y i hi le).Y A) : Prop :=
  SmallPole r i x ∧ Visit Y d x ((north le).f.app z) ∧
    ∃ w, hi.Named i x w ∧ Ray.Gets (east le) z w

/-- Every visit above that marking. -/
lemma beacon [Subsingleton R.I] [AllocationLaw R] [WrapAPI R.k]
    [PerfectRing A R.p] {x : Badge S A} {d : N.D.Stone} {y : (rig Y).Y A}
    (v : Visit Y d x y) (p : SmallPole r i x) (rb : r ≤ b) :
    ∃ z : (chart Y i hi le).Y A, (north le).f.app z = y ∧ Beacon Y r d x z := by
  obtain ⟨w,n⟩ := (AllocationLaw.named hi i x).mpr (Within.mono p rb)
  obtain ⟨k⟩ := WrapAPI.wrap (hi.branch i)
  let u := k.mark.app w
  have e : (hi.reed i Unit).base.app u = (S.forget le_top).app x.data :=
    (k.picked w).over.trans n.low.symm
  refine ⟨⟨(y,u),?_⟩,rfl,p,v,w,n,k.picked w⟩
  change Y.O.spBase.app (Y.M.special.map.app y) = ((hi.reed i Unit).focus le).app u
  rw [v, Reading.base, Reed.focus, comp_app, e, S.forget_forget]
  rfl

/-- One coin row, all sectors. Also choose representatives; cf. exists_covers. -/
structure Row (Y : N.Rig) (r : ℕ) (i : R.I) where
  a : ℕ
  l : Eon
  lo : l.Valid S a
  I : Finset ℤ
  sectors : R.band a ⊆ I
  V : Subgroup R.JAll
  small : V ≤ R.keystone l.t
  c : Set N.D.D
  coin : N.D.plaques.Coin V (R.border a) c
  P : Finset R.JAll
  cover : Covers V (a+r) P
  scanner : I → Y.O.reed.Map (lo.reed i Unit)
  reads (δ) : (scanner δ).Reads Y.r.scan (lo.part i c δ)

variable (w : Row Y r i)

abbrev window (δ : w.I) := small Y (w.scanner δ)

private abbrev pickOn (hi : H.Valid S b) (le : Y.O.level ≤ H.l)
    (δ : w.I) : Ray (chart Y i hi le) w.lo i :=
  (north le).trans (window w δ)

private lemma aligns [PerfectRing A R.p] {x : Badge S A} {d : N.D.Stone}
    {z : (chart Y i hi le).Y A} (h : Beacon Y r d x z) :
    Aligned r (pickOn w hi le) (east le) w.c d z := by
  refine ⟨x,h.1,fun δ => ?_,h.2.2⟩
  change (w.scanner δ).f.app (Y.M.special.map.app ((north le).f.app z)) = _
  rw [h.2.1]
  exact w.reads δ _ _

abbrev Pattern := {Q : Finset R.JAll // Q ⊆ w.P}

open Classical in
lemma lit_subset (d : N.D.Stone) : lit w.c d w.P ⊆ w.P :=
  Finset.filter_subset ..

variable [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]

/-- This invoice pays *that* part of the Haar family (both sides prior
to multiplying by the common measure-of-subgroup). -/
def Paid (Y : N.Rig) {r : ℕ} (w : Row Y r i)
    (hi : H.Valid S b) (le : Y.O.level ≤ H.l) (Q : Pattern w)
    (U : Set (chart Y i hi le).Y.Pt) : Prop :=
  ∃ allow : ∀ j ∈ Q.val, (j i).Allows w.a b,
    ∀ {F : Reed S} (g : F.Map (chart Y i hi le)), range (ptMap g.f) ⊆ U →
      BillMatch (fun δ => (g.trans (north le)).trans (window w δ))
        (g.trans (east le)) Q.val allow

variable {ι : Type}

/-- A constellation (stable open chart) for each pattern. -/
def Shines (Y : N.Rig) {r : ℕ} (rows : ι → Row Y r i)
    (hi : H.Valid S b) (le : Y.O.level ≤ H.l) : Prop :=
  ∀ Q : ∀ k, Pattern (rows k),
    ∃ U : Set (chart Y i hi le).Y.Pt, IsOpen U ∧ (chart Y i hi le).act.gd.Stable U ∧
      (∀ d, (∀ k, lit (rows k).c d (rows k).P = (Q k).val) →
        ∀ {A : R.Alg} [PerfectRing A R.p] (x : Badge S A) z,
          Beacon Y r d x z → ∀ p, point z p ∈ U) ∧
      ∀ k, Paid Y (rows k) hi le (Q k) U

omit [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R] in
private lemma allows : ∀ᶠ b in atTop, ∀ j ∈ w.P, (j i).Allows w.a b := by
  rw [eventually_all_finset]
  intro j _
  obtain ⟨b,h⟩ := (j i).exists_allows w.a
  exact eventually_atTop.mpr ⟨b,fun _ le => h.mono le⟩

variable [Finite ι] [Subsingleton R.I] [AllocationLaw R] [ReelLegible R] [EAPI R.k]

/-- Main comparison theorem of Stars. -/
lemma constellation (Y : N.Rig) {r : ℕ} (rows : ι → Row Y r i) :
    ∀ᶠ b in atTop, r ≤ b ∧ ∀ᶠ H in Eon.high,
      ∃ hi : H.Valid S b, ∃ le : Y.O.level ≤ H.l, Shines Y rows hi le := by
  filter_upwards [eventually_ge_atTop r,eventually_all.mpr fun k => allows (rows k)] with b rb allow
  refine ⟨rb,?_⟩
  filter_upwards [Eon.high_valid S b,Eon.high_large Y.O.level,
    (eventually_all.mpr fun k => star (rows k).lo i _ (allow k)).filter_mono Eon.high_atTop] with
      H hi large st
  have le := large.2.2
  refine ⟨hi,le,fun Q => ?_⟩
  choose U o t v p using fun k =>
    st k hi r _ _ _ (Q k).val (Q k).property _ (rows k).small (rows k).coin
      (rows k).cover (rows k).sectors _ (pickOn (rows k) hi le) (east le)
  refine ⟨⋂ k, U k, isOpen_iInter_of_finite o, .iInter t, ?_, ?_⟩
  · intro d e A _ x z h a
    exact mem_iInter.mpr fun k => v k d (e k) z (aligns (rows k) h) a
  · intro k
    exact ⟨fun j hj => allow k j ((Q k).property hj),
      fun g h => p k g (h.trans (iInter_subset _ _))⟩

end constellations
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars
