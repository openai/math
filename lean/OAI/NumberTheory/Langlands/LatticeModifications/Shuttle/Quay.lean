module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Reboarding
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.BoxDock
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShiftYard

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Sweeps reduced to gliding on countable lots
-/

@[expose] public section

open _root_.CategoryTheory DG Supply PIT

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {D : DGCat.{0}} [Stable D] {A : Face}

/-- Restriction of the raw category to countably many cells. -/
structure Lot (H : Hedge M) where
  goods : Set (Grain M.N)
  small : goods.Countable
  grown : goods ≤ (H.Grown : Set (Grain M.N))

namespace Lot

variable (s : Lot H)

abbrev yard (v : Viewer M) := Yard H.st.U v H.region (· ∈ s.goods)

abbrev into (v : Viewer M) : s.yard v ⥤ Raw H v :=
  Yard.lift _ _ _ (show (· ∈ s.goods) ≤ H.Grown from fun _ h => s.grown h)

lemma from_family {J : Type} [Countable J] {p : Grain M.N → Prop}
    (x : J → Raw H v) (h : ∀ j, p (x j).grain) :
    ∃ s : Lot H, (· ∈ s.goods) ≤ p ∧ ∀ j, (x j).grain ∈ s.goods :=
  ⟨⟨Set.range (fun j => (x j).grain), Set.countable_range _, by
      rintro _ ⟨j,rfl⟩; exact (x j).grown⟩,
    by rintro _ ⟨j,rfl⟩; exact h j, fun j => ⟨j,rfl⟩⟩

def Held (x : (cpx (Raw H v)).Obj) : Prop :=
  ∀ i, (x.cell i).grain ∈ s.goods

lemma liftCpx (x : (cpx (Raw H v)).Obj) (hx : s.Held x) :
    ∃ y, (cpx.map (s.into v)).obj y = x := by
  let cells : x.idx → s.yard v := fun i => ⟨_,hx i⟩
  exact ⟨cpx.mk x.idx cells x.shift x.d x.d_zero x.d_sq, rfl⟩

lemma full : (shuttleSeq (s.into v)).Full :=
  ((Yard.liftQFF _).post _).full

def Holds (X : Diag seq (cpx (Raw H v))) : Prop :=
  ∀ i, s.Held (X.ob i)

lemma rerun (X : Diag seq (cpx (Raw H v))) (h : s.Holds X) :
    ∃ W, Nonempty (X ≅ (shuttleSeq (s.into v)).obj W) ∧ ((shuttleSeq (s.into v)).obj W).ob = X.ob := by
  let k := cpx.map (s.into v)
  have g (i : ℕ) : ∃ y, k.obj y = X.ob i ∧ Nonempty (k.obj y ≅ X.ob i) :=
    let ⟨y,e⟩ := s.liftCpx (X.ob i) (h i)
    ⟨y,e,⟨eqToIso e⟩⟩
  obtain ⟨W,z,⟨e⟩⟩ := repack k (Yard.liftQFF _).full _ X g
  exact ⟨W,⟨e.symm⟩,funext z⟩

def High (w : Col → ℚ) : Prop :=
  ∀ a ∈ s.goods, w ≤ a.width

lemma from_piled {J : Type} [Countable J] {w : Col → ℚ}
    {X : J → Diag seq (cpx (Raw H v))} (h : ∀ j, Piled w (X j)) :
    ∃ s : Lot H, s.High w ∧ ∀ j, s.Holds (X j) := by
  obtain ⟨s,k,g⟩ := from_family (J := Σ j : J, Σ n : ℕ, ((X j).ob n).idx)
    (p := fun a => w ≤ a.width)
    (fun ⟨j,n,i⟩ => ((X j).ob n).cell i) (fun ⟨j,n,i⟩ => h j n i)
  exact ⟨s,k, fun j n i => g ⟨j,n,i⟩⟩

variable {j : Enh (cpx (Raw H v)) D}

/-- To clear any complex by a denominator, suffice the same input
on arbitrary finite lots. -/
lemma launch
    (go : ∀ w, H.st.F.supports w → ∀ (s : Lot H), s.goods.Finite → ∀ x,
      Raises j ((cpx.map (s.into v)).obj x) (fun a => w ≤ a.grain.width)) :
    Launch j := by
  intro w hw x
  let s : Lot H := ⟨Set.range (fun i => (x.cell i).grain), Set.countable_range _, by
    rintro _ ⟨i,rfl⟩; exact (x.cell i).grown⟩
  obtain ⟨y,e⟩ := s.liftCpx x (fun i => ⟨i,rfl⟩)
  rw [← e]
  exact go w hw s (Set.finite_range _) y

variable {P : Price D.triCat} {B : Crate A} {p : ℝ} {q : ℤ}

lemma flies {W : Diag seq (cpx (Raw H v))}
    (g : Glides j P p (s.into v) B.Packed (B.Gold q) (j.comp W))
    (hw : s.Holds W) {n : Type} [Finite n] {Y : n → Diag seq (cpx (Raw H v))}
    (hy : ∀ a, s.Holds (Y a)) (l : ∀ a, B.Packed (Y a)) (f : ∀ a, W ⟶ Y a) :
    Flies j P p B.Packed (B.Gold q) f := by
  obtain ⟨U,⟨e⟩,-⟩ := s.rerun W hw
  choose V d' t using fun a => s.rerun (Y a) (hy a)
  let d := fun a => (d' a).some
  let := s.full (v := v)
  choose k hk using fun a => (shuttleSeq (s.into v)).map_surjective (X := U) (Y := V a)
    (e.inv ≫ f a ≫ (d a).hom)
  refine Flies.iso (Y' := fun a => (shuttleSeq (s.into v)).obj (V a)) f e d ?_
  rw [← funext hk]
  refine g n U V k ⟨(j.post seq).h.mapIso e⟩ (fun a => ?_)
  unfold Crate.Packed Piled
  rw [t]
  exact l a

/-- To establish the sweeping axiom for a box, suffice gliding
(`Glides`, e.g. translated-input functorial denominator certificates of
`Glider`) on arbitrary countable lots with a common cell width bound,
after fixing also a strong displayed sequence: the gliding need only apply
to lift projects of that isomorphism type. By antitonicity of cost,
we may decrease the width bound and hence impose it simultaneously on
auxiliary inputs as well as the main input. -/
lemma sweep {θ : (Col → ℚ) → ℝ} (sub : A ⊆ H.st.F) (anti : Antitone θ)
    (dc : P.DirectComplete)
    (go : ∀ w, B.Core w → ∀ (p : ℝ) (q : ℤ), -(q : ℝ)-1 < p - θ (-w) →
      ∀ (s : Lot H), s.High w → ∀ X, P.StrongSeq X →
        Glides j P p (s.into v) B.Packed (B.Gold q) X) :
    Sweeps B sub P j θ := by
  apply sweeps _ dc
  intro w hw p q pay W st pile n _ Y l f
  obtain ⟨v',hv,m⟩ := merge_core (g := fun w i => Piled w (Y i))
    (fun _ _ e _ k a i => e.trans (k a i)) (fun i => (l i).1)
  let r := w ⊓ v'
  let Z : Option n → _ := (Option.elim · W Y)
  have piles : ∀ i, Piled r (Z i)
    | none => fun a i => inf_le_left.trans (pile a i)
    | some j => fun a i => inf_le_right.trans (m j a i)
  obtain ⟨s,h,g⟩ := from_piled piles
  exact s.flies (W := W) (Y := Y) (go r (hw.min hv) p q
    (pay.trans_le (sub_le_sub_left (anti (show -w ≤ -r from fun a => neg_le_neg (min_le_left _ _))) _))
    s h (j.comp W) st) (g none) (fun i => g (some i)) l f

end Lot

end

/-!
## Compress the Raw rooms leaving a spare bank

Motions on a countably-directed set (countably incomplete year frame); agree at any requested tiny region eventually. Used to settle tasks, including script inputs.
-/

@[expose] public section

open _root_.CategoryTheory PIT Filter

namespace Parking

private theorem bud {S : Store} {r a : S.Region} (h : S.Bank r) (u : a ≤ r) (v : S.Tiny a) :
    ∃ m b, S.act m ⊤ ≤ r ∧ b ≤ r ∧ S.Bank b ∧ Disjoint (S.act m ⊤) b ∧ S.Agree a m 1 := by
  obtain ⟨p,b,⟨n,hn⟩,hb,i,j,d⟩ := (h.sdiff v).split
  obtain ⟨m,e,f⟩ := S.glue (r := a) (m := 1) (n := n) (by
    rw [S.one_act]
    exact (disjoint_sdiff_self_right.mono_right (((S.act_mono _ le_top).trans hn).trans i)))
  have w : S.act m ⊤ ≤ a ⊔ p := by
    rw [← sup_compl_eq_top (x := a), S.act_sup, e _ le_rfl, S.one_act, f _ le_rfl]
    exact sup_le_sup le_rfl ((S.act_mono _ le_top).trans hn)
  exact ⟨m,b, w.trans (sup_le u (i.trans sdiff_le)), j.trans sdiff_le, hb,
    ((disjoint_sdiff_self_right.mono_right j).sup_left d).mono_left w,e⟩

variable {I : Type} {M : Machine I}

/-- Request to fix a tiny storage region. -/
structure Pin (U : UFrame I) (r : Region M) where
  lock : Region M
  le (i) : lock i ≤ r i
  tiny (i) : (M.bench i).S.Tiny (lock i)

variable {U : UFrame I} {r : Region M}

namespace Pin

instance : Nonempty (Pin U r) := ⟨⟨fun _ => ⊥, fun _ => bot_le, fun _ => Store.tiny_bot _⟩⟩

instance : Preorder (Pin U r) where
  le x y := ∀ᶠ i in U.f, x.lock i ≤ y.lock i
  le_refl _ := .of_forall fun _ => le_rfl
  le_trans _ _ _ a b := (a.and b).mono fun _ h => h.1.trans h.2

def merge (x y : Pin U r) : Pin U r where
  lock i := x.lock i ⊔ y.lock i
  le i := sup_le (x.le i) (y.le i)
  tiny i := (x.tiny i).sup (y.tiny i)

instance : IsDirectedOrder (Pin U r) :=
  ⟨fun x y => ⟨merge x y, .of_forall fun _ => le_sup_left, .of_forall fun _ => le_sup_right⟩⟩

lemma swarm [U.CI] (x : ℕ → Pin U r) : ∃ y, ∀ n, x n ≤ y := by
  obtain ⟨f,h⟩ := UFrame.CI.exists_tendsto U
  let z := Nat.rec (motive := fun _ => Pin U r) (x 0) (fun n t => merge t (x (n+1)))
  refine ⟨⟨fun i => (z (f i)).lock i, fun _ => le .., fun _ => tiny ..⟩, fun n =>
    (h.eventually (eventually_ge_atTop n)).mono fun i hi => ?_⟩
  change (x n).lock i ≤ (z (f i)).lock i
  generalize f i = k at *
  induction k, hi using Nat.le_induction with
  | base => cases n; exact le_rfl; exact le_sup_right
  | succ _ _ ih => exact ih.trans le_sup_left

instance [U.CI] : CountableInterFilter (atTop : Filter (Pin U r)) where
  countable_sInter_mem S hc hm := by
    rcases Set.eq_empty_or_nonempty S with rfl | h
    · simp
    obtain ⟨x,rfl⟩ := hc.exists_eq_range h
    choose y hy using fun n => mem_atTop_sets.mp (hm (x n) ⟨n,rfl⟩)
    obtain ⟨z,hz⟩ := swarm y
    refine mem_atTop_sets.mpr ⟨z, fun w hw => Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨n,rfl⟩
    exact hy n w ((hz n).trans hw)

end Pin

abbrev Bank (U : UFrame I) (r : Region M) :=
  ∀ᶠ i in U.f, (M.bench i).S.Bank (r i)

/-- One way of compressing arrows into seed region with a spare bank. -/
structure Spot (U : UFrame I) (r : Region M) where
  drive (i : I) : (M.bench i).S.Move
  spare : Region M
  inside : ∀ᶠ i in U.f, (M.bench i).S.act (drive i) ⊤ ≤ r i
  sub : ∀ᶠ i in U.f, spare i ≤ r i
  bank : Bank U spare
  fresh : ∀ᶠ i in U.f, Disjoint ((M.bench i).S.act (drive i) ⊤) (spare i)

def Pinned (p : Spot U r) (x : Pin U r) : Prop :=
  ∀ᶠ i in U.f, (M.bench i).S.Agree (x.lock i) (p.drive i) 1

lemma exists_pinned (h : Bank U r) (x : Pin U r) :
    ∃ p, Pinned p x := by
  obtain ⟨m,h⟩ := U.eventually_exists.mp
    (h.mono fun i hi => bud hi (x.le i) (x.tiny i))
  obtain ⟨b,h⟩ := U.eventually_exists.mp h
  simp only [eventually_and] at h
  obtain ⟨v,w,a,d,g⟩ := h
  exact ⟨⟨m,b,v,w,a,d⟩,g⟩

def steer (h : Bank U r) (x : Pin U r) : Spot U r := (exists_pinned h x).choose

lemma pinned_steer (h : Bank U r) (x : Pin U r) :
    ∀ᶠ y in atTop, Pinned (steer h y) x :=
  (eventually_ge_atTop x).mono fun y hy =>
    (((exists_pinned h y).choose_spec).and hy).mono fun _ e => e.1.mono e.2

end Parking

end

/-!
## Moving a lot
-/

@[expose] public section

namespace Parking

open _root_.CategoryTheory PIT Filter
open scoped Ac

namespace Spot

variable {I : Type} {M : Machine I} {U : UFrame I} {r : Region M} (p : Spot U r)
  {v : Viewer M} {q : Grain M.N → Prop} {a b : Yard U v r q}

def bay : Region M := fun i => (M.bench i).S.act (p.drive i) ⊤

def tilt : Tilt U r := ⟨p.drive,p.inside⟩

variable (v q) in
abbrev go : Yard U v r q ⥤ Yard U v r q := p.tilt.shift le_rfl

def arrow (f : a ⟶ b) : a ⟶ b := (p.go v q).map f

lemma year (f : a ⟶ b) :
    ∀ᶠ i in U.f, Yard.year (p.arrow f) i = p.tilt.push v (Yard.year f i) :=
  p.tilt.year_shift le_rfl f

lemma docked (f : a ⟶ b) :
    ∀ᶠ i in U.f, (v.lamp i).eye.store.Supports (p.bay i)
      (Yard.year (p.arrow f) i).arr := by
  filter_upwards [p.year f] with i h
  rw [h]
  exact (v.lamp i).eye.store.supports_move (p.drive i) (Yard.year f i).arr

lemma map_steer (h : Bank U r) (f : a ⟶ b) :
    ∀ᶠ x in atTop, (steer h x).arrow f = f := by
  choose s t hs using fun i => (v.lamp i).eye.store.exists_tiny (Yard.year f i).arr
  let y : Pin U r := ⟨fun i => s i ⊓ r i, fun _ => inf_le_right,
    fun i => (t i).mono inf_le_left⟩
  filter_upwards [pinned_steer h y] with x hx
  apply Yard.year_ext
  filter_upwards [Yard.safe f, (steer h x).year f, hx] with i u g w
  rw [g]
  exact ((hs i).inf u.room).fix w

end Spot
end Parking

end

/-!
## Settled itineraries: final raw-lot reductions
-/

@[expose] public section

open _root_.CategoryTheory DG Supply PIT Parking Filter

namespace Lot

variable {I : Type} {M : Machine I} {H : Hedge M}
  (s : Lot H) (v : Viewer M) (p : Spot H.st.U H.region)

/-- Include lot with arrows moved; this is the assignment which will be reboarded. -/
abbrev visit : s.yard v ⥤ Raw H v :=
  s.into v ⋙ p.go v _

variable {s v}

lemma docked {a b : s.yard v} (f : a ⟶ b) :
    ∀ᶠ i in H.st.U.f, (v.lamp i).eye.store.Supports (p.bay i)
      (Yard.year ((s.visit v p).map f) i).arr :=
  p.docked ((s.into v).map f)

lemma settles (h : Bank H.st.U H.region) :
    Settles atTop (fun x => s.visit v (steer h x)) (s.into v) where
  obj _ := .of_forall fun _ => rfl
  map f := (Spot.map_steer h ((s.into v).map f)).mono fun _ g => heq_of_eq g

variable {D : DGCat.{0}} [Stable D] {A : Face} {P : Price D.triCat}
  {j : Enh (cpx (Raw H v)) D} {B : Crate A}

/-- Boost any finite lot after any parking move. -/
def Rises (j : Enh (cpx (Raw H v)) D) : Prop :=
  ∀ w, H.st.F.supports w → ∀ (s : Lot H), s.goods.Finite →
    ∀ t, Booster j (s.visit v t) (fun a => w ≤ a.grain.width)

/-- Glide criterion on countable lots after any parking move. -/
def Floats (j : Enh (cpx (Raw H v)) D) (P : Price D.triCat)
    (B : Crate A) (θ : (Col → ℚ) → ℝ) : Prop :=
  ∀ w, B.Core w → ∀ (r : ℝ) (q : ℤ), -(q : ℝ)-1 < r - θ (-w) →
    ∀ (s : Lot H), s.High w → ∀ X, P.StrongSeq X →
      ∀ t, Glider j P r (s.visit v t) B.Packed (B.Gold q) X

variable [MoritaLaw]

lemma Rises.advances (h : Rises j) (b : Bank H.st.U H.region)
    (dc : P.DirectComplete) : Advances P j := by
  refine Launch.advances (launch fun w hw s fin => ?_) dc
  exact settles_raises (settles b) (fun _ => h w hw s fin _)

lemma Floats.sweeps [H.st.U.CI] {θ : (Col → ℚ) → ℝ} (h : Floats j P B θ)
    (b : Bank H.st.U H.region) (sub : A ⊆ H.st.F) (anti : Antitone θ)
    (dc : P.DirectComplete) : Sweeps B sub P j θ := by
  refine sweep sub anti dc ?_
  intro w hw r q hr s hi X hx
  exact settles_glides (settles b) (fun _ => h w hw r q hr s hi X hx _)

end Lot

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
