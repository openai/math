module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetCore

/-! # Iso jet bundles -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {T T' U : Space k} {l m d : ℕ∞}

namespace isoJet

variable (p k n E l) in
/-- Source and target of the iso. -/
def ends : isoJet p k n E l ⟶ latSpace p k n E ×ₛ latSpace p k n E :=
  prod.lift (src ..) (tgt ..)

@[reassoc (attr := simp)] lemma ends_fst :
    ends p k n E l ≫ prod.fst = src .. := rfl

@[reassoc (attr := simp)] lemma ends_snd :
    ends p k n E l ≫ prod.snd = tgt .. := rfl

@[reassoc (attr := simp)] lemma lower_ends (h : m ≤ l) :
    lower h ≫ ends p k n E m = ends .. := by
  apply prod.hom_ext <;> simp

end isoJet


variable (l) (i o : T ⟶ latSpace p k n E)

/-- Isomorphisms `i ≃ o` to precision `l`. -/
def isoBundle : Space k := pb (prod.lift i o) (isoJet.ends p k n E l)


namespace isoBundle

def base : isoBundle l i o ⟶ T := pb.fst ..

def jet : isoBundle l i o ⟶ isoJet p k n E l := pb.snd ..

lemma isPullback :
    IsPullback (jet l i o) (base ..) (isoJet.ends ..) (prod.lift i o) :=
  (pb.isPullback ..).flip

@[reassoc (attr := simp)] lemma jet_src :
    jet l i o ≫ isoJet.src .. = base .. ≫ i :=
  congrArg (· ≫ prod.fst) (isPullback l i o).w

@[reassoc (attr := simp)] lemma jet_tgt :
    jet l i o ≫ isoJet.tgt .. = base .. ≫ o :=
  congrArg (· ≫ prod.snd) (isPullback l i o).w

variable {l i o}

lemma hom_ext {f g : U ⟶ isoBundle l i o}
    (hb : f ≫ base .. = g ≫ base ..) (hj : f ≫ jet .. = g ≫ jet ..) : f = g :=
  pb.hom_ext hb hj

section
variable (b : U ⟶ T) (j : U ⟶ isoJet p k n E l)
  (hs : j ≫ isoJet.src .. = b ≫ i)
  (ht : j ≫ isoJet.tgt .. = b ≫ o)
include hs ht

def lift : U ⟶ isoBundle l i o := pb.lift b j (prod.hom_ext hs.symm ht.symm)

@[reassoc (attr := simp)] lemma lift_base : lift b j hs ht ≫ base .. = b := rfl

@[reassoc (attr := simp)] lemma lift_jet : lift b j hs ht ≫ jet .. = j := rfl

end

variable (i o)


/-- Lower precision. -/
def lower (h : m ≤ l) : isoBundle l i o ⟶ isoBundle m i o :=
  lift (base ..) (jet .. ≫ isoJet.lower h) (by simp) (by simp)

@[reassoc (attr := simp)] lemma lower_base (h : m ≤ l) :
    lower i o h ≫ base .. = base .. := rfl

@[reassoc (attr := simp)] lemma lower_jet (h : m ≤ l) :
    lower i o h ≫ jet .. = jet .. ≫ isoJet.lower h := rfl

@[simp] lemma lower_refl :
    lower i o le_rfl = 𝟙 (isoBundle l i o) :=
  hom_ext (by simp) (by simp)

@[reassoc (attr := simp)] lemma lower_lower (h : m ≤ l) (h' : d ≤ m) :
    lower i o h ≫ lower i o h' = lower i o (h'.trans h) :=
  hom_ext (by simp) (by simp)

lemma isPullback_lower (h : m ≤ l) :
    IsPullback (jet l i o) (lower i o h) (isoJet.lower h) (jet m i o) := by
  refine .of_bot ?_ (lower_jet i o h).symm (isPullback ..)
  rw [isoJet.lower_ends, lower_base]
  exact isPullback ..

section
variable (l) {i o} {i' o' : T' ⟶ latSpace p k n E}
  (a : T' ⟶ T) (hi : a ≫ i = i') (ho : a ≫ o = o')
include hi ho

/-- Compare bundles over maps of bases. -/
def map : isoBundle l i' o' ⟶ isoBundle l i o :=
  lift (base .. ≫ a) (jet ..) (by simp [hi]) (by simp [ho])


@[reassoc (attr := simp)] lemma map_base : map l a hi ho ≫ base .. = base .. ≫ a := rfl

@[reassoc (attr := simp)] lemma map_jet : map l a hi ho ≫ jet .. = jet .. := rfl

lemma isPullback_map :
    IsPullback (map l a hi ho) (base ..) (base ..) a := by
  refine .of_right ?_ (map_base l a hi ho) (isPullback ..)
  rw [map_jet, show a ≫ prod.lift i o = prod.lift i' o' from prod.hom_ext hi ho]
  exact isPullback ..

variable {l}

@[reassoc (attr := simp)] lemma map_lower (h : m ≤ l) :
    map l a hi ho ≫ lower i o h = lower i' o' h ≫ map m a hi ho :=
  hom_ext (by simp) (by simp)

lemma isPullback_map_lower (h : m ≤ l) :
    IsPullback (map l a hi ho) (lower i' o' h) (lower i o h) (map m a hi ho) := by
  refine .of_right ?_ (map_lower a hi ho h) (isPullback_lower _ _ h)
  rw [map_jet, map_jet]
  exact isPullback_lower _ _ h

end

end isoBundle

end OAI.NumberTheory.Langlands.LatticeModifications
