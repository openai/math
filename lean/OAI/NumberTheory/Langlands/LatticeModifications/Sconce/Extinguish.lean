module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Inlet
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Departure

/-!
# Extinguishing unused sides

For a station tracing just one side in every slot,
we can make the quake ordinary by omitting the other side.
Here we do so even with multiple slots and badges, provided
the same side is used globally.

Deep enough poses after extinguishing lift to regular moorings
beforehand; their physical cuts are identical.
Thus lower bounds for ordinary stations transfer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {A : Badges}

abbrev extinguish (r : Station I l y) (s : Bool) :
    Station I l (fun n => (y n).solo s) where
  x := r.x
  lens := r.lens
  s := r.s
  s0 := r.s0
  v i := ⟨(r.v i).tag⟩
  v0 := ⟨r.v0.tag⟩

variable {r : Station I l y} {s : Bool}


variable (h : r.Valid U A) (hs : ∀ b ∈ A, r.s0.side b.col = s)
include h hs

lemma extinguish_valid : (extinguish r s).Valid U A where
  legal z hz := ⟨fun _ => (h.legal _ hz).neutral s,.inl rfl⟩
  standard := h.standard
  v := h.v
  strict b hb := by
    have k := h.strict b hb
    rw [hs b hb] at k
    exact k
  s := h.s
  flight := h.flight

omit hs
open Campaign Watcher

private lemma anchor :
    ∃ D : ℝ, 0 < D ∧ ∀ n, ∀ᶠ m in atTop, ∀ᶠ i in U.f, ∀ x : r.poses A i,
      (∀ z, ((x.pair z).string s).Anchored D n) →
      x.Moored m ∧ ∀ z t, ((x.pair z).string t).Bounded m := by
  let w := Watcher.direct r.v (⟨Subtype.val, fun _ => s,
    fun z => (h.legal _ z.property).neutral s⟩ : Viewlet l y A.slots)
  have hw : w.view.Views A.slots := ⟨fun z => z.property,fun z => ⟨z,rfl⟩,Subtype.val_injective⟩
  obtain ⟨D,Dp,dep⟩ := w.depart hw h.v h.legal .refl 1 one_pos
  refine ⟨D,one_pos.trans_le Dp,fun n => ?_⟩
  obtain ⟨s',net⟩ := kept_net (w.view.scene r.v0) D n

  filter_upwards [eventually_all.mpr (fun y : s' => dep y.val)] with m hm
  filter_upwards [eventually_all.mpr hm,w.back_cross hw h.v .refl D] with i hi back x hx
  obtain ⟨y,ys,hxy⟩ := net _ ((kept_cross (back x)).mp (show Kept _ _ _ from hx))
  obtain ⟨a,b⟩ := hi ⟨y,ys⟩ x ((back x).trans hxy)
  exact ⟨a.mono (inv_le_one_of_one_le₀ (by simp)) le_rfl,b⟩

private lemma complete :
    ∀ᶠ i in U.f, ∀ z : A.slots, ((r.v i).quake z).Complete := by
  refine eventually_all.mpr fun z => ?_
  obtain ⟨_,d,_,_,use⟩ := Scope.Quake.Open.local_toll (h.legal _ z.property).orders
  filter_upwards [eventually_all.mpr (h.v _ z.property · d)] with i hi
  exact (use ((r.v i).quake z) rfl (TagSynch.symm hi)).complete


omit h
open scoped Ac
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  (V : ∀ i, Vox R p (C i)) (P : Reserve)

private lemma cut {i} (side : ∀ b ∈ A, (r.s i).side b.col = s)
    (x : r.poses A i) (y : (extinguish r s).poses A i)
    (pair : ∀ z, (x.pair z).site s = ⟨(y.pair z).string s,(y.pair z).label⟩)
    (offset : x.offset = y.offset) :
    r.cut (V i) P A i x = (extinguish r s).cut (V i) P A i y := by
  refine (V i).weave.tuck_congr _ _ _ fun ⟨b,c⟩ hb => ?_
  have bA := (Badges.mem_withZoom.mp hb).1
  have zA : b.slot ∈ A.slots := Finset.mem_image_of_mem _ bA
  rw [Vox.signalCut_eq _ _ _ _ _ _ (b,c) zA,Vox.signalCut_eq _ _ _ _ _ _ (b,c) zA]
  have eq : x.songs (r.s i) b zA = y.songs (r.s i) b zA := by
    funext m j
    unfold Venue.Pose.songs Venue.Pose.site
    rw [side b bA,pair,offset]
    rfl
  simp only [eq]


include h hs

private lemma lift :
    ∃ D : ℝ, 0 < D ∧ ∀ n, ∃ m, ∀ᶠ i in U.f, ∀ y,
      (extinguish r s).Allows A n i y → y.Anchored D n →
      ∃ x, r.Quay A m i x ∧ r.cut (V i) P A i x = (extinguish r s).cut (V i) P A i y := by
  obtain ⟨D,Dp,deep⟩ := anchor (s:=s) h
  refine ⟨D,Dp,fun n => ?_⟩
  obtain ⟨m,mn,hm⟩ := ((eventually_ge_atTop n).and (deep n)).exists
  refine ⟨m,?_⟩
  filter_upwards [hm,complete h,(eventually_all_finset A).mpr h.s.side] with i hi cp side y hy dy
  choose p hp using fun z => (cp z s).surjective ⟨(y.pair z).string s,(y.pair z).label⟩
  dsimp only at hp
  let x : r.poses A i := ⟨p,y.offset⟩
  obtain ⟨moor,bdd⟩ := hi x fun z => by
    change ((p z).site s).string.Anchored D n
    rw [hp]
    exact dy z s
  refine ⟨x,⟨⟨fun z => ⟨?_,bdd z⟩,hy.inside⟩,moor⟩,
    cut V P (fun b hb => (side _ hb).trans (hs _ hb)) x y hp rfl⟩
  change ((p z).site s).label ∈ _
  rw [hp]
  exact ((hy.tier z).mono mn).label


lemma extinguish_covers [U.CI] [Serre.Available.{0}] (G : Gears)
    (hv : (r.capsule V G P A).Valid U)
    (hw : ((extinguish r s).capsule V G P A).Valid U)
    (v : Viewport U) (c : ℝ) (cp : 0 ≤ c) :
    ∃ D : ℝ, 0 < D ∧ ∀ a,
      ((r.capsule V G P A).dialTone hv v).Covers a (r.Home U A) (fun _ => c) →
      (((extinguish r s).capsule V G P A).dialTone hw v).Covers a
        ((extinguish r s).Below U A D) (fun _ => c) := by
  obtain ⟨D,Dp,deep⟩ := lift h hs V P
  refine ⟨D,Dp,fun a ha => Surface.covers_iUnion.mpr fun n => ?_⟩
  obtain ⟨m,hm⟩ := deep n
  have honors := SaleBook.covers_sees.mp (Surface.covers_iUnion.mp ha m)
  obtain ⟨z,showz,tight⟩ := honors.tight (H:=c) (.of_forall fun x => by
    unfold Set.indicator
    split
    · exact le_rfl
    · exact cp)
  refine SaleBook.Tight.covers ?_ showz
  intro ε e
  filter_upwards [hm,tight ε e] with i hi ti y
  unfold Set.indicator
  split
  · next hy =>
      obtain ⟨x,hx,eq⟩ := hi y hy.1 hy.2
      specialize ti x
      change (r.capsule V G P A).cut i x = _ at eq
      rw [Set.indicator_of_mem (by exact hx),Capsule.book_item,eq] at ti
      exact ti
  · erw [SaleBook.item_free _ _ _ le_rfl,gap_eq_zero.mpr bot_le]
    exact mul_nonneg e.le (mul_nonneg (v.width_pos _).le (SaleBook.mass_pos _ _ _).le)

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
