module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Seal
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Sealed covers via generic slicing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support

open Langlands
open Langlands.AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}
variable [BM (Space k)] [Fog k]

open Filter

variable [Good Y] {s : Set X.BasePts} {R : X.BasePts → Set Y.BasePts}

lemma Seal.erase (e : Seal s R)
    {g : X.BasePts → Y.BasePts} (q : Pol s g) (n : ∀ x ∈ s, g x ∈ R x) :
    Seal s (fun x => R x \ {g x}) where
  apart h _ p m _ _ pa pb ma mb :=
    e.apart h p m pa pb (fun t ht => (ma t ht).1) (fun t ht => (mb t ht).1)
  proper {_} _ {u} h {f} p m {P} hp := by
    let V := graph u (fun x => R (f x))
    have l := (e.base p m).lc h
    have a : Pol V (fun z => f z.1) := p.after .fst (fun _ hz => hz.1)
    have d : Shut V (fun z => z.2 ≠ g (f z.1)) :=
      e.apart l a (fun _ hz => m hz.1) .snd
        (q.after a (fun _ hz => m hz.1)) (fun _ hz => hz.2) (fun _ hz => n _ (m hz.1))
    refine (e.proper h p m (d.push (hp.mono fun _ hz =>
      ⟨hz.1.1, hz.1.2, hz.2⟩))).congr fun x _ => ?_
    exact exists_congr fun y => and_assoc.symm

variable [Good X]

lemma Seal.card (e : Seal s R) (hs : IsLocallyClosed s)
    (fin : ∀ x ∈ s, (R x).Finite) (d : ℕ) :
    Shut s (fun x => d ≤ (R x).ncard) := by
  induction d generalizing X with
  | zero => exact Shut.all (fun _ _ => Nat.zero_le _)
  | succ d ih =>
    have e' : Seal (graph s R) (fun z => R z.1 \ {z.2}) :=
      (e.base .fst (fun _ hz => hz.1)).erase .snd (fun _ hz => hz.2)
    have sh := ih e' (e.lc hs) (fun _ hz => (fin _ hz.1).sdiff)
    refine (e.push hs sh).congr ?_
    intro x hx
    change (∃ y ∈ R x, d ≤ (R x \ {y}).ncard) ↔ _
    constructor
    · rintro ⟨y, hy, l⟩
      rw [Set.ncard_sdiff_singleton_of_mem hy] at l
      have pos := (Set.ncard_pos (fin _ hx)).mpr ⟨_, hy⟩
      omega
    · intro k
      obtain ⟨y, hy⟩ := (Set.ncard_pos (fin _ hx)).mp (Nat.zero_lt_of_lt k)
      exact ⟨_, hy, (Set.ncard_sdiff_singleton_of_mem hy).symm ▸ Nat.le_sub_one_of_lt k⟩

lemma Seal.cast (e : Seal s R) (hs : IsLocallyClosed s) (ns : s.Nonempty)
    (alive : ∀ x ∈ s, (R x).Finite ∧ (R x).Nonempty) :
    ∃ d U, IsOpen U ∧ (s ∩ U).Nonempty ∧ Casting d (s ∩ U) R := by
  classical
  have h : ∃ d, ∃ x ∈ s, (R x).ncard = d := by
    obtain ⟨x, hx⟩ := ns
    exact ⟨_, x, hx, rfl⟩
  let d := Nat.find h
  obtain ⟨x, hx, xd⟩ : ∃ x ∈ s, (R x).ncard = d := Nat.find_spec h
  obtain ⟨C, c, q⟩ := e.card hs (fun y hy => (alive y hy).1) (d+1)
  have a := alive x hx
  refine ⟨d, _, c.isOpen_compl, ⟨x, hx, ?_⟩, e.mono Set.inter_subset_left,
    xd ▸ (Set.ncard_pos a.1).mpr a.2, ?_⟩
  · intro h'
    have := (q _ hx).mpr h'
    omega
  · intro y hy
    exact Nat.le_antisymm
      (Nat.le_of_not_gt (fun g => hy.2 ((q _ hy.1).mp g)))
      (Nat.find_min' h ⟨y, hy.1, rfl⟩)

omit [Good Y] in
lemma rat_immersion {j : X ⟶ Y} (h : Immersion j) : IsEmbedding (ptFn j) :=
  .of_comp (rat_app j) (rat_cont Y) (h.pt.comp (rat_emb X))

lemma project_shut (uc : UniversallyClosed (toPt Y))
    {P} (p : Shut (zone s Y) P) :
    Shut s (fun x => ∃ y, P (duo x y)) := by
  obtain ⟨c, h, e⟩ := p
  refine ⟨_, uc_closed (uc.base (prod.isPullback X Y).flip) c h, ?_⟩
  intro x hx
  exact ⟨fun ⟨y, q⟩ => ⟨_, (e _ hx).mp q, rfl⟩,
    by rintro ⟨⟨x, y⟩, q, rfl⟩; exact ⟨y, (e _ hx).mpr q⟩⟩

lemma erase_hull [Good Z] {j : Y ⟶ Z} (ij : Immersion j)
    (uc : UniversallyClosed (toPt Z))
    (r : Shut (zone s Z) (fun q => q.2 ∈ ptFn j '' R q.1))
    {P} (p : Shut (graph s R) P) :
    Shut s (fun x => ∃ y ∈ R x, P (duo x y)) := by
  have i : Immersion (prod.map (𝟙 X) j) := by
    apply ij.base (j := prod.snd) (u := prod.snd)
    exact IsPullback.of_bot (prod.isPullback ..).flip rfl (prod.isPullback ..).flip
  obtain ⟨c, h, e⟩ := p
  obtain ⟨t, g, rfl⟩ := (rat_immersion i).isInducing.isClosed_iff.mp h
  refine (project_shut uc (r.and (Shut.of _ g))).congr ?_
  intro x hx
  constructor
  · rintro ⟨z, ⟨y, hy, e'⟩, k⟩
    change ptFn j y = z at e'
    subst z
    exact ⟨y, hy, (e _ ⟨hx, hy⟩).mpr k⟩
  · rintro ⟨y, hy, k⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (e _ ⟨hx, hy⟩).mp k⟩

def off (R : X.BasePts → Set Y.BasePts) (x : X.BasePts) : Set (Y ×ₛ Y).BasePts :=
  {q | q.1 ∈ R x ∧ q.2 ∈ R x ∧ q.1 ≠ q.2}

omit [Good X] in
lemma seal_hull [Good Z] {j : Y ⟶ Z} (ij : Immersion j)
    (uc : UniversallyClosed (toPt Z))
    (r : Shut (zone s Z) (fun q => q.2 ∈ ptFn j '' R q.1))
    (a : Shut (zone s (Y ×ₛ Y)) (fun q => q.2 ∈ off R q.1)) :
    Seal s R where
  proper h f p m _ k :=
    erase_hull (R := fun t => R (f t)) ij uc (r.pol ((p.zone_pre Z).pair .snd) (zone_lc h Z) (fun q h => m (x := q.1) h)) k
  apart h _ p m _ _ pa pb ma mb :=
    (a.pol (p.pair (pa.pair pb)) h (fun _ h => m h)).congr fun t ht =>
      ⟨fun g => g.2.2, fun g => ⟨ma t ht, mb t ht, g⟩⟩

lemma shrink_shut (cr : IsConstructible (graph s R)) (fin : ∀ x ∈ s, (R x).Finite) :
    ∃ U ∈ wide s, IsOpen U ∧ Shut (zone (s ∩ U) Y) (fun q => q.2 ∈ R q.1) := by
  obtain ⟨U, w, o, p⟩ := wide_open (edge_avoid (s := s) cr (fun _ h => h.1)
    (fun x h => (fin x h).subset (fun _ h => h.2)))
  exact ⟨U, w, o, closure (graph s R), isClosed_closure,
    fun _ h => ⟨fun g => subset_closure ⟨h.1, g⟩, fun g => (p _ h _ g).2⟩⟩

omit [Good Y] [Fog k] [BM (Space k)] [Good X] in
lemma graph_inter (R : X.BasePts → Set Y.BasePts) (s u) :
    graph (s ∩ u) R = graph s R ∩ zone u Y :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

omit [Good Y] [Fog k] [BM (Space k)] [Good X] in
lemma graph_post (s) (R : X.BasePts → Set Y.BasePts) (f : Y ⟶ Z) :
    graph s (fun x => ptFn f '' R x) = ptFn (prod.map (𝟙 X) f) '' graph s R := by
  ext ⟨x, z⟩
  constructor
  · rintro ⟨h, y, g, e⟩
    exact ⟨duo x y, ⟨h, g⟩, Prod.ext rfl e⟩
  · rintro ⟨p, h, e⟩
    rw [← e]
    exact ⟨h.1, _, h.2, rfl⟩

lemma graph_off (cr : IsConstructible (graph s R)) :
    IsConstructible (graph s (off R)) := by
  let d : Set (X ×ₛ (Y ×ₛ Y)).BasePts := {p | p.2.1 = p.2.2}
  have c : IsClosed d :=
    (Pol.snd.one.eq Pol.snd.two isOpen_univ.isLocallyClosed).closed
  let f := prod.map (𝟙 X) (prod.fst (X := Y) (Y := Y))
  let g := prod.map (𝟙 X) (prod.snd (X := Y) (Y := Y))
  have e : graph s (off R) =
      ptFn f ⁻¹' graph s R ∩ (ptFn g ⁻¹' graph s R ∩ dᶜ) :=
    Set.ext fun _ => ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, ⟨a, c⟩, d⟩,
      fun ⟨⟨a, b⟩, ⟨_, c⟩, d⟩ => ⟨a, b, c, d⟩⟩
  rw [e]
  exact (c_pre f cr).inter ((c_pre g cr).inter c.isOpen_compl.cstr)

lemma generic_seal (hull : Hullable Y) (cr : IsConstructible (graph s R))
    (fin : ∀ x ∈ s, (R x).Finite) :
    ∃ U ∈ wide s, IsOpen U ∧ Seal (s ∩ U) R := by
  obtain ⟨P, _, j, ij, c⟩ := hull
  obtain ⟨U, hu, ou, a⟩ := shrink_shut (graph_off cr)
    (fun x h => ((fin x h).prod (fin x h)).subset fun _ h => ⟨h.1, h.2.1⟩)
  have g : IsConstructible (graph s (fun x => ptFn j '' R x)) := by
    rw [graph_post]
    exact c_image _ cr
  obtain ⟨V, hv, ov, b⟩ := shrink_shut g (fun x h => (fin x h).image _)
  exact ⟨U ∩ V, inter_mem hu hv, ou.inter ov,
    seal_hull ij c (b.mono fun _ h => ⟨h.1, h.2.2⟩) (a.mono fun _ h => ⟨h.1, h.2.1⟩)⟩

lemma generic_cast (hull : Hullable Y)
    (hs : IsLocallyClosed s) (ns : s.Nonempty)
    (cr : IsConstructible (graph s R))
    (alive : ∀ᶠ x in wide s, (R x).Finite ∧ (R x).Nonempty) :
    ∃ d U, IsOpen U ∧ (s ∩ U).Nonempty ∧ Casting d (s ∩ U) R := by
  obtain ⟨V, hv, ov, a⟩ := wide_open alive
  have cv : IsConstructible (graph (s ∩ V) R) := by
    rw [graph_inter]
    exact cr.inter (zone_lc ov.isLocallyClosed Y).cstr
  obtain ⟨W, hw, ow, e⟩ := generic_seal hull cv (fun _ h => (a _ h).1)
  obtain ⟨d, Z, o, n, c⟩ := e.cast
    ((hs.inter ov.isLocallyClosed).inter ow.isLocallyClosed)
    (hit (hit ns hv) hw) (fun _ h => a _ h.1)
  simp only [Set.inter_assoc] at n c
  exact ⟨d, _, ov.inter (ow.inter o), n, c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Support
