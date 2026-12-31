module

public import OAI.NumberTheory.Langlands.AG.Higher.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Seal
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Fuel transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support

open Langlands
open Langlands.AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}
variable [BM (Space k)] [Fog k]

lemma coat_range [Good X] [Good Y] (f : Y ⟶ X) :
    coat (Set.range (ptFn f)) = Set.range (ptMap f) := by
  change coat (Set.range f.app) = _
  rw [← tr_range]
  exact coat_tr (cp_range f)

lemma Casting.covers [Good X] [Good Y] {f : Y ⟶ X} {d : ℕ}
    (h : Casting d Set.univ (fun x => ptFn f ⁻¹' {x}))
    (hull : Hullable Y) (sep : Separated (toPt X)) : Covered f where
  uc := by
    obtain ⟨P, _, j, im, c⟩ := hull
    let v := prod.lift f j
    have vi : Immersion v :=
      .of_comp (g := prod.snd) im (sep.base (prod.isPullback ..))
    have cast : Casting d Set.univ (fun x => ptFn j '' (ptFn f ⁻¹' {x})) := by
      refine h.transport (Pol.snd.post j) ?_
      intro x _
      let := im.mono
      exact Set.InjOn.bijOn_image ((Space.mono_iff_injective j).mp inferInstance _).injOn
    have g := (cast.sealed isOpen_univ.isLocallyClosed)
    have r : IsClosed (Set.range (ptFn v)) := by
      refine ((g.congr (Q := fun q => q ∈ Set.range (ptFn v)) ?_).mono
        (fun _ _ => trivial)).closed
      intro q _
      exact ⟨fun ⟨y, hy, e⟩ => ⟨y, Prod.ext hy e⟩,
        by rintro ⟨y, rfl⟩; exact ⟨y, rfl, rfl⟩⟩
    have vc := vi.closedImm ((coat_range v) ▸ coat_closed r)
    exact vc.universallyClosed.comp (c.base (prod.isPullback X P).flip)
  diag := by
    let Δ := pb.lift (𝟙 _) (𝟙 _) (show 𝟙 Y ≫ f = 𝟙 Y ≫ f from rfl)
    rw [← coat_range]
    apply coat_open
    apply isClosed_compl_iff.mp
    have q := h.apart isOpen_univ.isLocallyClosed (Pol.of (pb.fst f f ≫ f))
      (fun _ _ => trivial) (Pol.of (pb.fst f f)) (Pol.of (pb.snd f f))
      (fun _ _ => rfl) (fun x _ => x.2.symm)
    refine (q.congr (Q := fun x => x ∈ (Set.range (ptFn Δ))ᶜ) ?_).closed
    intro x _
    exact not_congr ⟨fun e => ⟨_, Subtype.ext (Prod.ext rfl e)⟩, by rintro ⟨_, rfl⟩; rfl⟩
  count := ⟨d, h.pos, fun x => h.count x trivial⟩

/-- The Fuel property for a locally closed set. -/
def Hot (F : Fuel k) (s : Set X.BasePts) (m i : ℤ) : Prop :=
  F.ok (loc s) m i

variable {s : Set X.BasePts} {t : Set Y.BasePts}

lemma Snapshot.hot [Good X] {j : Y ⟶ loc s} (h : Snapshot s j) (F : Fuel k) (m i) :
    Hot F s m i ↔ F.ok Y m i := by
  have := h.good
  have := loc_good h.lc
  obtain ⟨p, _, _, _, e⟩ := h.snow
  exact (F.perfect e m i).symm

lemma Hot.empty (F : Fuel k) (X : Space k) [Good X] (m i) :
    Hot F (∅ : Set X.BasePts) m i := by
  have := loc_good (X := X) isOpen_empty.isLocallyClosed
  refine F.empty ?_ m i
  refine ⟨fun x => ?_⟩
  obtain ⟨y, _⟩ := PlotAPI.enough isOpen_univ.cstr ⟨x, trivial⟩
  exact (patch isOpen_empty.cstr).mem y

lemma Snapshot.polylift [Good X] [Good Y]
    {a : T ⟶ loc s} {b : Z ⟶ loc t} (ha : Snapshot s a) (hb : Snapshot t b)
    {f} (p : Pol s f) (m : Set.MapsTo f s t) :
    ∃ g : T ⟶ Z, ∀ x, view b (ptFn g x) = f (view a x) := by
  obtain ⟨u, e⟩ := p.eval ha.probe _ ha.mem
  have := ha.good
  have := hb.good
  have := loc_good hb.lc
  obtain ⟨v, h⟩ := (patch hb.lc.cstr).lifts u (fun x =>
    show ptFn u x ∈ _ from (e x).symm ▸ m (ha.mem x))
  obtain ⟨g, rfl⟩ := Fog.lift hb.snow ha.probe v
  exact ⟨g, fun x => (congrArg (fun j => ptFn j x) h).trans (e x)⟩

namespace Hot
open Snapshot

variable [Good X] [Good Y] {F : Fuel k} {m i : ℤ}

lemma via (hs : IsLocallyClosed s) (ht : IsLocallyClosed t)
    {f} (p : Pol s f) (maps : Set.MapsTo f s t)
    {d} (cover : Casting d t (fun y => s ∩ f ⁻¹' {y}))
    (hot : Hot F s m i) : Hot F t m i := by
  rcases t.eq_empty_or_nonempty with e|⟨y, hy⟩
  · rw [e]
    exact .empty ..
  obtain ⟨T, a, ha⟩ := snapshot hs
  obtain ⟨Z, b, hb⟩ := snapshot ht
  obtain ⟨g, h⟩ := ha.polylift hb p maps
  have := ha.good
  have := hb.good
  refine (hb.hot ..).mpr (F.cover (?_ : Covered g) ((ha.hot ..).mp hot))
  refine Casting.covers (d := d) ?_ ha.hull hb.sep
  let r z := s ∩ f ⁻¹' {view b z}
  have c : Casting d Set.univ r :=
    cover.base (Pol.of _) (fun z _ => hb.mem z)
  obtain ⟨u, hu⟩ : (s ∩ f ⁻¹' {y}).Nonempty := by
    by_contra e
    have := cover.count y hy
    rw [Set.not_nonempty_iff_eq_empty.mp e, Set.ncard_empty] at this
    exact cover.pos.ne this
  have : Nonempty T.BasePts :=
    (ha.image.symm.subset hu.1).nonempty
  let inv := Function.invFun (view a)
  have hi x (hx : x ∈ s) : view a (inv x) = x :=
    Function.invFun_eq (ha.image.symm.subset hx)
  refine c.transport (a := fun q => inv q.2) (ha.pol ?_) ?_
  · exact Pol.snd.congr fun _ hq => hi _ hq.2.1
  · intro z _
    refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun v hv => ?_⟩
    · change ptFn g (inv x) = z
      apply hb.emb.injective
      rw [h, hi _ hx.1]
      exact hx.2
    · exact (hi x hx.1).symm.trans ((congrArg (view a) e).trans (hi y hy.1))
    · change ptFn g v = z at hv
      subst z
      exact ⟨view a v, ⟨ha.mem v, (h v).symm⟩, ha.emb.injective (hi _ (ha.mem v))⟩

lemma transfer (hs : IsLocallyClosed s) (ht : IsLocallyClosed t)
    {f : X.BasePts → Y.BasePts} {g}
    (p : Pol s f) (q : Pol t g) (mf : Set.MapsTo f s t) (mg : Set.MapsTo g t s)
    (e : Set.LeftInvOn g f s) (e' : Set.LeftInvOn f g t)
    (hot : Hot F s m i) : Hot F t m i := by
  refine via hs ht p mf (d := 1) ?_ hot
  refine (Casting.single q).transport Pol.snd ?_
  intro y hy
  have ef : s ∩ f ⁻¹' {y} = {g y} := by
    ext x
    exact ⟨fun ⟨hx, h⟩ => (e hx).symm.trans (congrArg g h), by
      rintro (rfl : x = _)
      exact ⟨mg hy, e' hy⟩⟩
  rw [ef]
  exact Set.bijOn_id _

lemma on {j : Y ⟶ X} (hj : Patch j s) (hs : IsLocallyClosed s) :
    Hot F s m i ↔ F.ok Y m i := by
  have := loc_good hs
  obtain ⟨e, _⟩ := hj.loc_iso hs
  obtain ⟨_, _, h⟩ := snapshot hs
  obtain ⟨p, _, _, _, _⟩ := h.snow
  exact F.perfect (PerfectEquiv.of_isIso p e.inv) m i

lemma on_all : Hot F (Set.univ : Set X.BasePts) m i ↔ F.ok X m i :=
  on (Patch.id X) isOpen_univ.isLocallyClosed

lemma zero (hs : IsLocallyClosed s) (F : Fuel k) (i : ℤ) : Hot F s 0 i := by
  have := loc_good hs
  exact F.zero _

lemma mono (hs : IsLocallyClosed s) {n} (le : n ≤ m) (h : Hot F s m i) : Hot F s n i := by
  have := loc_good hs
  exact F.mono le h

lemma inside {j : Y ⟶ X} (hj : Patch j s) (hs : IsLocallyClosed s)
    (ht : IsLocallyClosed t) :
    Hot F (ptFn j '' t) m i ↔ Hot F t m i := by
  have := loc_good ht
  exact on (hj.comp (patch ht.cstr)) (hj.image hs ht)

lemma excise (hs : IsLocallyClosed s) {c} (hc : IsClosed c)
    (h : Hot F (s ∩ c) m i) (h' : Hot F (s \ c) m i) : Hot F s m i := by
  have := loc_good hs
  have w := patch hs.cstr
  let b := ptFn (co s) ⁻¹' c
  have cb : IsClosed b := hc.preimage (rat_app _)
  have hb : Hot F b m i := by
    apply (inside w hs cb.isLocallyClosed).mp
    unfold b
    rw [Set.image_preimage_eq_inter_range,
      show Set.range (ptFn (co s)) = s from w.range hs, Set.inter_comm]
    exact h
  have hb' : Hot F bᶜ m i := by
    apply (inside w hs cb.isOpen_compl.isLocallyClosed).mp
    change Hot F (ptFn (co s) '' (ptFn (co s) ⁻¹' cᶜ)) _ _
    rw [Set.image_preimage_eq_inter_range,
      show Set.range (ptFn (co s)) = s from w.range hs, Set.inter_comm]
    exact h'
  refine F.excise (coat_closed cb) hb ?_
  have e : coat bᶜ = (coat b)ᶜ := by
    rw [← coat_tr ((coat_closed cb).isOpen_compl.cstr)]
    change _ = coat (tr (coat b))ᶜ
    rw [tr_coat cb.cstr]
  rw [← e]
  exact hb'

lemma affine (hs : IsLocallyClosed s) (ι : Type) [Finite ι]
    [Good (AffSpace (pt k) ι)] :
    Hot F (cross (Set.univ : Set (AffSpace (pt k) ι).BasePts) s)
      (m + Nat.card ι) (i + Nat.card ι) ↔ Hot F s m i := by
  let T := AffSpace (pt k) ι
  have := loc_good hs
  have sq : IsPullback (prod.map (𝟙 T) (co s)) prod.snd prod.snd (co s) :=
    by apply IsPullback.flip; exact IsPullback.of_bot (prod.isPullback ..).flip rfl (prod.isPullback ..).flip
  have p : Patch (prod.map (𝟙 T) (co s)) (cross Set.univ s) := by
    rw [cross_pre, Set.preimage_univ, Set.univ_inter]
    exact (patch hs.cstr).base sq
  rw [on p (cross_lc isOpen_univ.isLocallyClosed hs)]
  exact F.prod _ ι m i

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Hot
