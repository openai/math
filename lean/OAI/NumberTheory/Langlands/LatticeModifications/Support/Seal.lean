module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Fog

/-!
# Sealed families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

variable {s t : Set X.BasePts} {R : X.BasePts → Set Y.BasePts}

/-- Incidence for a family. -/
def graph (s : Set X.BasePts) (R : X.BasePts → Set Y.BasePts) :
    Set (X ×ₛ Y).BasePts :=
  {p | p.1 ∈ s ∧ p.2 ∈ R p.1}

variable [BM (Space k)]

/-- Solutions R(x) depend properly in x∈s, with no collisions. -/
structure Seal (s : Set X.BasePts) (R : X.BasePts → Set Y.BasePts) : Prop where
  proper {T : Space k} [Good T] {u : Set T.BasePts} (h : IsLocallyClosed u)
      {f} (p : Pol u f) (m : Set.MapsTo f u s)
      {P : (T ×ₛ Y).BasePts → Prop} :
    Shut (graph u (fun t => R (f t))) P →
    Shut u (fun t => ∃ y ∈ R (f t), P (duo t y))
  apart {T : Space k} [Good T] {u : Set T.BasePts} (h : IsLocallyClosed u)
      {f} (p : Pol u f) (m : Set.MapsTo f u s)
      {a b : T.BasePts → Y.BasePts}
      (pa : Pol u a) (pb : Pol u b)
      (ma : ∀ t ∈ u, a t ∈ R (f t))
      (mb : ∀ t ∈ u, b t ∈ R (f t)) :
    Shut u (fun t => a t ≠ b t)

/-- Sealed with positive constant finite count. -/
structure Casting (d : ℕ) (s : Set X.BasePts)
    (R : X.BasePts → Set Y.BasePts) : Prop extends Seal s R where
  pos : 0 < d
  count (x) : x ∈ s → (R x).ncard = d

namespace Seal

lemma base (e : Seal s R) {u : Set T.BasePts} {f}
    (p : Pol u f) (m : Set.MapsTo f u s) : Seal u (fun t => R (f t)) where
  proper h _ pp mm := e.proper h (p.after pp mm) (m.comp mm)
  apart h _ pp mm := e.apart h (p.after pp mm) (m.comp mm)

lemma mono (e : Seal s R) (le : t ⊆ s) : Seal t R :=
  e.base (.self _) (fun _ h => le h)

lemma push [Good X] (e : Seal s R) (hs : IsLocallyClosed s)
    {P} (h : Shut (graph s R) P) : Shut s (fun x => ∃ y ∈ R x, P (duo x y)) :=
  e.proper hs (.self _) (fun _ => id) h

variable [Fog k] [Good X] [Good Y]

lemma member (e : Seal s R) (hs : IsLocallyClosed s)
    {f : X.BasePts → Y.BasePts} (p : Pol s f) :
    Shut s (fun x => f x ∈ R x) := by
  have q := (p.zone_pre Y).eq .snd (zone_lc hs Y)
  refine (e.push hs (q.mono fun _ h => h.1)).congr ?_
  intro x _
  change (∃ y ∈ R x, f x = y) ↔ _
  simp

lemma sealed (e : Seal s R) (hs : IsLocallyClosed s) :
    Shut (zone s Y) (fun p => p.2 ∈ R p.1) :=
  (e.base .fst (fun _ => id)).member (zone_lc hs Y) .snd

lemma lc (e : Seal s R) (hs : IsLocallyClosed s) : IsLocallyClosed (graph s R) :=
  (e.sealed hs).lc (zone_lc hs Y)

lemma pushPair (e : Seal s R) (hs : IsLocallyClosed s)
    {P : ((X ×ₛ Y) ×ₛ Y).BasePts → Prop}
    (h : Shut (graph (graph s R) (fun p => R p.1)) P) :
    Shut s (fun x => ∃ y ∈ R x, ∃ z ∈ R x, y ≠ z ∧ P (duo (duo x y) z)) := by
  refine e.push hs (P := fun p =>
    ∃ z ∈ R p.1, p.2 ≠ z ∧ P (duo p z)) ?_
  let V := graph s R
  let A := graph V (fun p => R p.1)
  have ha : Seal V (fun p => R p.1) :=
    e.base .fst (fun _ hp => hp.1)
  have q : Shut A (fun r => r.1.2 ≠ r.2) :=
    e.apart (ha.lc (e.lc hs)) (Pol.fst.one) (fun _ hp => hp.1.1)
      (Pol.fst.two) .snd (fun _ hp => hp.1.2) (fun _ hp => hp.2)
  exact ha.push (e.lc hs) (q.and h)

omit [Good X] in
lemma transport [Good Z] (e : Seal s R)
    {Q : X.BasePts → Set Z.BasePts}
    {d : (X ×ₛ Y).BasePts → Z.BasePts}
    (pd : Pol (graph s R) d)
    (bij : ∀ x ∈ s, Set.BijOn (fun y => d (duo x y)) (R x) (Q x)) :
    Seal s Q where
  proper {T} _ {u} hu {f} p m {P} hp := by
    have e' := e.base p m
    let V := graph u (fun t => R (f t))
    have pf : Pol V (fun q => f q.1) :=
      p.after .fst (fun _ h => h.1)
    have pp : Pol V (fun q => d (duo (f q.1) q.2)) :=
      pd.after (pf.pair .snd) (fun _ h => ⟨m h.1, h.2⟩)
    refine (e'.push hu (hp.pol (Pol.fst.pair pp) (e'.lc hu)
      (fun _ h => ⟨h.1, (bij _ (m h.1)).mapsTo h.2⟩))).congr ?_
    intro t ht
    change (∃ y ∈ R (f t), P (duo t (d (duo (f t) y)))) ↔ _
    rw [← (bij _ (m ht)).image_eq]
    simp
  apart {T} _ {u} hu {f} p m {a b} pa pb ma mb := by
    have e' := e.base p m
    let V := graph u (fun t => R (f t))
    let A := graph V (fun r => R (f r.1))
    have pf : Pol V (fun q => f q.1) :=
      p.after .fst (fun _ h => h.1)
    have pp : Pol V (fun q => d (duo (f q.1) q.2)) :=
      pd.after (pf.pair .snd) (fun _ h => ⟨m h.1, h.2⟩)
    have ca := (pa.after .fst (fun _ (h : _ ∈ V) => h.1)).eq pp (e'.lc hu)
    have cb := (pb.after .fst (fun _ (h : _ ∈ V) => h.1)).eq pp (e'.lc hu)
    have ha : IsLocallyClosed A :=
      (e'.base .fst (fun _ h => h.1)).lc (e'.lc hu)
    refine (e'.pushPair hu ((ca.pol .fst ha (fun _ h => h.1)).and
      (cb.pol (Pol.fst.one.pair .snd) ha (fun _ h => ⟨h.1.1, h.2⟩)))).congr ?_
    intro t ht
    have w := bij _ (m ht)
    constructor
    · rintro ⟨y, hy, z, hz, n, ay, bz⟩ eq
      exact n (w.injOn hy hz (ay.symm.trans (eq.trans bz)))
    · intro n
      obtain ⟨y, hy, ay⟩ := w.surjOn (ma _ ht)
      obtain ⟨z, hz, bz⟩ := w.surjOn (mb _ ht)
      exact ⟨y, hy, z, hz, fun h => n (ay.symm.trans (h ▸ bz)),
        ay.symm, bz.symm⟩

omit [Good X] [Good Y] in
lemma single {f : X.BasePts → Y.BasePts} (p : Pol s f) :
    Seal s (fun x => {f x}) where
  proper h _ pp m P hp :=
    (hp.pol ((Pol.self _).pair (p.after pp m)) h
      (fun _ hx => ⟨hx, rfl⟩)).congr fun _ _ => by simp
  apart h _ pp m _ _ _ _ ma mb :=
    Shut.nil fun t ht ne => ne ((Set.mem_singleton_iff.mp (ma t ht)).trans
      (Set.mem_singleton_iff.mp (mb t ht)).symm)

omit [Good X] [Good Y] in
private lemma around
    (k : ∀ x ∈ s, ∃ V, IsOpen V ∧ x ∈ V ∧ Seal (s ∩ V) R)
    [Good T] {u : Set T.BasePts} (hu : IsLocallyClosed u)
    {f} (p : Pol u f) (m : Set.MapsTo f u s)
    {t} (ht : t ∈ u) :
    ∃ W, IsOpen W ∧ t ∈ W ∧ Seal (u ∩ W) (fun t => R (f t)) := by
  obtain ⟨V, o, x, l⟩ := k _ (m ht)
  obtain ⟨w, ow, e⟩ := continuousOn_iff'.mp (p.cont hu) V o
  exact ⟨w, ow, (e.subset ⟨x, ht⟩).1,
    l.base (p.mono Set.inter_subset_left)
      (fun _ h => ⟨m h.1, (e.symm.subset ⟨h.2, h.1⟩).1⟩)⟩

omit [Good X] [Good Y] in
lemma glue (k : ∀ x ∈ s, ∃ V, IsOpen V ∧ x ∈ V ∧ Seal (s ∩ V) R) :
    Seal s R where
  proper h _ p m _ hp := Shut.glue fun t ht => by
    obtain ⟨w, o, x, l⟩ := around k h p m ht
    exact ⟨w, o, x, l.push (h.inter o.isLocallyClosed) (hp.mono fun _ z => ⟨z.1.1, z.2⟩)⟩
  apart h _ p m _ _ pa pb ma mb := Shut.glue fun t ht => by
    obtain ⟨w, o, x, l⟩ := around k h p m ht
    exact ⟨w, o, x, l.apart (h.inter o.isLocallyClosed) (.self _) (fun _ => id)
      (pa.mono Set.inter_subset_left) (pb.mono Set.inter_subset_left)
      (fun t h => ma t h.1) (fun t h => mb t h.1)⟩

end Seal

namespace Casting

variable {d : ℕ}

lemma base (e : Casting d s R) {u : Set T.BasePts} {f}
    (p : Pol u f) (m : Set.MapsTo f u s) : Casting d u (fun t => R (f t)) :=
  ⟨e.toSeal.base p m, e.pos, fun _ h => e.count _ (m h)⟩

lemma mono (e : Casting d s R) (le : t ⊆ s) : Casting d t R :=
  e.base (.self _) (fun _ h => le h)

variable [Fog k]

lemma transport [Good Y] [Good Z] (e : Casting d s R)
    {Q : X.BasePts → Set Z.BasePts}
    {a : (X ×ₛ Y).BasePts → Z.BasePts}
    (p : Pol (graph s R) a)
    (bij : ∀ x ∈ s, Set.BijOn (fun y => a (duo x y)) (R x) (Q x)) :
    Casting d s Q :=
  ⟨e.toSeal.transport p bij, e.pos, fun x h =>
    (bij x h).ncard_eq.symm.trans (e.count x h)⟩

lemma single {f : X.BasePts → Y.BasePts} (p : Pol s f) :
    Casting 1 s (fun x => {f x}) :=
  ⟨Seal.single p, by decide, fun _ _ => Set.ncard_singleton _⟩

lemma glue (pos : 0 < d)
    (k : ∀ x ∈ s, ∃ V, IsOpen V ∧ x ∈ V ∧ Casting d (s ∩ V) R) :
    Casting d s R where
  toSeal := Seal.glue fun x h => by
    obtain ⟨V, o, p, q⟩ := k x h
    exact ⟨V, o, p, q.toSeal⟩
  pos := pos
  count x h := by
    obtain ⟨V, _, p, q⟩ := k x h
    exact q.count x ⟨h, p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Casting
