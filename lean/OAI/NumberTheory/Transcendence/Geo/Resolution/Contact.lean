module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Problem

/-!
# Permitted centers and contact

The goal is to obtain a problem which is not Bad, using only Permitted
centers. The gentle mode is used with mark 1 and asks for a transverse
section at the end instead of empty cosupport. In this mode centers
must avoid points with a transverse section.

Simple problems admit a contact section; we allow an exceptional set of
labels for transversality, which will shrink.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

/-- Square of the maximal ideal on the deepest stratum, modulo H. -/
def Border.deep (B : Border P) (H : Ideal P.A) : Ideal P.A :=
  fil (H ⊔ B.zone B.active) P.m 2

namespace Problem

variable (p)

/-- This point needs improvement. -/
def Bad (B : Border P) (gentle : Prop) : Prop :=
  p.Hit ∧ (gentle → p.I ≤ B.deep p.H)

structure Permitted (B : Border P) (gentle : Prop) (C : Ideal P.A) : Prop where
  accept : p.Accept C
  shield : p.Shield B C
  bad : C ≠ ⊤ → p.Bad B gentle

lemma bad_iff (hn : ¬ gentle) : p.Bad B gentle ↔ p.Hit :=
  ⟨And.left, fun h => ⟨h, fun hg => (hn hg).elim⟩⟩

lemma permitted_iff (hn : ¬ gentle) :
    p.Permitted B gentle C ↔ p.Accept C ∧ p.Shield B C :=
  ⟨fun h => ⟨h.accept, h.shield⟩, fun ⟨a,h⟩ =>
    ⟨a,h,fun ne => (p.bad_iff hn).mpr (a.hit ne)⟩⟩

lemma permits_top : p.Permitted B gentle ⊤ :=
  ⟨p.accepts_top, fun _ ne => (ne rfl).elim, fun ne => (ne rfl).elim⟩

def topJet : Ideal P.A := jets p.H ((m:ℕ)-1) p.I

def Contact (B : Border P) (R : Finset ℕ) (c : ℕ) : Prop :=
  ∃ t ∈ p.topJet, Meets B R (p.H ⊔ van t) (c+1)

lemma topJet_one (p : Problem P 1) : p.topJet = p.I := rfl

variable {p} {t : P.A}

lemma Accept.topJet (a : p.Accept C) (h : Neat p.H) (hc : Neat C) : p.topJet ≤ C :=
  (accept_jets h hc).mp a

lemma contact_empty (e : p.H = ⊤) : p.Contact B R c :=
  ⟨0, p.topJet.zero_mem, by rw [e, top_sup_eq]; exact meets_top⟩

lemma Simple.contact (hs : p.Simple) (h : Clean p.H c) :
    p.Contact B B.labels c := by
  by_cases ne : p.H = ⊤
  · exact contact_empty ne
  obtain ⟨t, ht, hc⟩ := h.exists_contact m.pos (hs ne)
  exact ⟨t, ht, meets_of_subset B.active_subset hc⟩

lemma Contact.mono (hc : p.Contact B F c) (le : F ⊆ R) : p.Contact B R c :=
  let ⟨t, ht, hm⟩ := hc
  ⟨t, ht, hm.mono le⟩

lemma section_iff {H : Ideal P.A} (h : Fits B F H c) (ne : H ≠ ⊤) :
    Meets B F (H ⊔ van t) (c+1) ↔ t ∉ B.deep H := by
  rw [meets_iff]
  have iffT (T) (ht : T ⊆ B.active) (hd : Disjoint F T) :
      Clean (H ⊔ van t ⊔ B.zone T) (c+1+T.card) ↔
        t ∉ fil (H ⊔ B.zone T) P.m 2 := by
    rw [sup_right_comm, add_right_comm]
    exact (h.meets T hd).section_iff (sup_proper ne (B.zone_proper.mpr ht))
  constructor
  · intro hm
    have ht := Finset.sdiff_subset (s := B.active) (t := F)
    have hd := Finset.disjoint_sdiff (s := F) (t := B.active)
    have e : F ∪ B.active \ F = B.active := Finset.union_sdiff_of_subset (h.active ne)
    rw [Border.deep, ← e, B.zone_union, ← sup_assoc, sup_eq_left.mpr h.le]
    exact (iffT _ ht hd).mp (hm _ ht hd)
  · exact fun hn _ ht hd => (iffT _ ht hd).mpr fun he =>
      hn (fil_mono (sup_le_sup le_rfl (B.zone_mono ht)) le_rfl he)

lemma contact_iff (h : Fits B F p.H c) :
    p.Contact B F c ↔ (p.H ≠ ⊤ → ¬ p.topJet ≤ B.deep p.H) := by
  constructor
  · rintro ⟨t,ht,hm⟩ ne le
    exact (section_iff h ne).mp hm (le ht)
  · intro hn
    by_cases ne : p.H = ⊤
    · exact contact_empty ne
    obtain ⟨t,ht,ht'⟩ := SetLike.not_le_iff_exists.mp (hn ne)
    exact ⟨t,ht,(section_iff h ne).mpr ht'⟩

lemma contact_of_not_bad (h : Fits B F p.H c) (hb : ¬ p.Bad B gentle) :
    p.Contact B F c := by
  refine (contact_iff h).mpr fun ne le => hb ⟨?_, fun _ => le_jets.trans le⟩
  exact (accept_jets h.neat P.neat_m).mpr (le.trans (fil_le
    (sup_le (le_m ne) (le_m (B.zone_proper.mpr le_rfl))) (by decide : 0 < 2)))

lemma Contact.not_bad (hc : p.Contact B F c) (h : Fits B F p.H c)
    (hg : gentle) (hm : m = 1) :
    ¬ p.Bad B gentle := by
  subst m
  exact fun hb => (contact_iff h).mp hc hb.1.proper (hb.2 hg)

lemma Accept.contact_ratio (a : p.Accept s.C) (h : Neat p.H)
    (ht : t ∈ p.topJet) {e : Q.A} (he : van e = s.E) :
    ∃ t' ∈ (p.turn s).topJet, s.φ t = e*t' ∧
      s.strict (p.H ⊔ van t) = (p.turn s).H ⊔ van t' := by
  have hm := a.topJet h s.neat ht
  obtain ⟨t',eq⟩ := s.exists_ratio hm he
  refine ⟨t',s.jets_ratio h a.le a.order m.pos ht he eq,eq,?_⟩
  rw [s.strict_sup a.le (van_le.mpr hm), s.strict_van hm he eq]
  rfl

lemma Contact.turn (hc : p.Contact B R c) (h : Neat p.H)
    (x : Cross B B' s S) (a : p.Accept s.C) :
    (p.turn s).Contact B' R c := by
  obtain ⟨t,ht,hm⟩ := hc
  obtain ⟨e,he⟩ := s.exists_generator
  obtain ⟨t',ht',_,eq⟩ := a.contact_ratio h ht he
  refine ⟨t',ht',?_⟩
  rw [← eq]
  exact x.meets hm (sup_le a.le (van_le.mpr (a.topJet h s.neat ht)))

lemma Contact.remove (hc : p.Contact B (insert i R) c) (h : Fits B F p.H c)
    (le : F ⊆ R) (hb : i ∈ B.active → ¬ p.Bad B gentle) :
    p.Contact B R c := by
  by_cases hi : i ∈ B.active
  · exact (contact_of_not_bad h (hb hi)).mono le
  obtain ⟨t,ht,hm⟩ := hc
  refine ⟨t,ht,hm.mono_active fun j hj => ?_⟩
  obtain ⟨hj,ha⟩ := Finset.mem_inter.mp hj
  exact (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; exact hi ha)

end Problem

end OAI.NumberTheory.Transcendence.Resolution
