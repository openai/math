module

public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Neutral tape paths over a node predicate

We do not pad paths by identities; if needed supply an identity edge explicitly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open scoped Ac

variable {C D H : Ac} {A B : Type*}

/-- A nonempty path, using edges which evaluate as isomorphisms. -/
inductive Route (X : A → C)
    (E : (a b : A) → Mor (X a) (X b) → Prop)
    (P : A → Prop) : (a b : A) → IsoA (X a) (X b) → Prop where
  | edge {a b} {i} : P a → P b → E a b i.hom → Route X E P a b i
  | symm {a b} {i} : Route X E P a b i → Route X E P b a i.symm
  | trans {a b c} {i j} :
      Route X E P a b i → Route X E P b c j → Route X E P a c (i.trans j)

variable {X : A → C} {E : (a b : A) → Mor (X a) (X b) → Prop} {P : A → Prop}
variable {a b : A} {i : IsoA (X a) (X b)}

lemma Route.ends (w : Route X E P a b i) : P a ∧ P b := by
  induction w with
  | edge ha hb _ => exact ⟨ha,hb⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1, jh.2⟩

lemma Route.push [Abel C] (k : (a : A) → Sb (X a))
    (exactEdge : ∀ {a b}, P a → P b → ∀ {i : IsoA (X a) (X b)},
      E a b i.hom → i.hom.push (k a) = k b)
    (w : Route X E P a b i) : i.hom.push (k a) = k b := by
  induction w with
  | edge ha hb he => exact exactEdge ha hb he
  | symm _ ih =>
    change (IsoA.inv _).push _ = _
    rw [← ih, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
  | trans _ _ ih jh =>
    change (_ ≫ₐ _).push _ = _
    rw [Mor.seq_push, ih, jh]

lemma Route.change {E' : (a b : A) → Mor (X a) (X b) → Prop} {P' : A → Prop}
    (changeEdge : ∀ {a b}, P a → P b → ∀ {i : IsoA (X a) (X b)},
      E a b i.hom → Route X E' P' a b i)
    (w : Route X E P a b i) : Route X E' P' a b i := by
  induction w with
  | edge ha hb he => exact changeEdge ha hb he
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

variable {Y : B → D} {E' : (a b : B) → Mor (Y a) (Y b) → Prop} {P' : B → Prop}
variable (L : AF C H) (R : AF D H)
variable {x x' x'' : C} {y y' y'' : D}

def Clinks (s : IsoA (L x) (R y)) (t : IsoA (L x') (R y')) (f : Mor x x') (g : Mor y y') :=
  L.map f ≫ₐ t.hom = s.hom ≫ₐ R.map g

section

variable {L R} {s : IsoA (L x) (R y)} {t : IsoA (L x') (R y')}

lemma Clinks.symm {i : IsoA x x'} {j : IsoA y y'}
    (h : Clinks L R s t i.hom j.hom) : Clinks L R t s i.inv j.inv := by
  unfold Clinks
  apply (L.iso i).hom_isIso.cancel_left.mp
  change L.map i.hom ≫ₐ _ = _
  rw [← Mor.seq_assoc, ← L.map_seq, i.hom_inv, L.map_aid, Mor.aid_seq]
  change _ = L.map i.hom ≫ₐ _
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, ← R.map_seq, j.hom_inv, R.map_aid, Mor.seq_aid]

lemma Clinks.seq {u : IsoA (L x'') (R y'')}
    {f : Mor x x'} {g : Mor y y'} {f' : Mor x' x''} {g' : Mor y' y''}
    (h : Clinks L R s t f g) (k : Clinks L R t u f' g') :
    Clinks L R s u (f ≫ₐ f') (g ≫ₐ g') := by
  unfold Clinks
  rw [L.map_seq,R.map_seq,Mor.seq_assoc,k, ← Mor.seq_assoc,h,Mor.seq_assoc]

end

theorem Route.cross
    (link : (a : A) → (b : B) → IsoA (L (X a)) (R (Y b)) → Prop)
    (full : ∀ a, P a → ∃ b i, link a b i)
    (crossEdge : ∀ {a c}, P a → P c → ∀ {i : IsoA (X a) (X c)}, E a c i.hom →
      ∀ {b d s t}, link a b s → link c d t →
        ∃ j, Route Y E' P' b d j ∧ Clinks L R s t i.hom j.hom)
    (w : Route X E P a b i) {a' b' s t} (hs : link a a' s) (ht : link b b' t) :
    ∃ j, Route Y E' P' a' b' j ∧ Clinks L R s t i.hom j.hom := by
  induction w generalizing a' b' with
  | edge ha hb he => exact crossEdge ha hb he hs ht
  | symm _ ih =>
    obtain ⟨_,v,h⟩ := ih ht hs
    exact ⟨_,v.symm,h.symm⟩
  | trans w _ ih jh =>
    obtain ⟨_,_,hu⟩ := full _ w.ends.2
    obtain ⟨_,v,h⟩ := ih hs hu
    obtain ⟨_,w,k⟩ := jh hu ht
    exact ⟨_,v.trans w,h.seq k⟩

variable [Abel C] [Abel D] [Abel H]

def Paints (s : IsoA (L x) (R y)) (K : Sb x) (K' : Sb y) :=
  s.hom.push (L.sub K) = R.sub K'

variable {L R} {s : IsoA (L x) (R y)} {t : IsoA (L x') (R y')} {K : Sb x} {K' : Sb y}

lemma Paints.push (hl : L.Exact) (hr : R.Exact) {f : Mor x x'} {g : Mor y y'}
    (h : Clinks L R s t f g) (k : Paints L R s K K') :
    Paints L R t (f.push K) (g.push K') := by
  unfold Paints
  rw [hl.sub_push,hr.sub_push, ← Mor.seq_push,h,Mor.seq_push,k]

lemma Paints.le_of_le (hl : L.Faithful) (h : Paints L R s K K')
    {J : Sb x} {J' : Sb y} (j : Paints L R s J J') (le : K' ≤ J') : K ≤ J := by
  rw [← hl.sub_le_sub, ← s.hom_isIso.monic.push_le_push,h,j]
  exact R.sub_mono le

lemma Paints.eq_of_eq (hl : L.Faithful) (h : Paints L R s K K')
    {J : Sb x} {J' : Sb y} (j : Paints L R s J J') (e : K' = J') : K = J :=
  le_antisymm (h.le_of_le hl j e.le) (j.le_of_le hl h e.ge)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
