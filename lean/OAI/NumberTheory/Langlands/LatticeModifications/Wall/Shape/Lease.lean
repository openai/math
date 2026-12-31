module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Track

/-!
# Marked matrix atlas

* `lease`: the marking branch over the matrix atlas
* `target`: forgetting trimming and marking data
* `board`: to the marking branch over the based trimmed atlas (`ship`)
* `leaseMap`: change levels and family base (using lowering compatibility `RoadAPI`)
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R) {Y Y' Y'' : Space R.k} {t t' t'' m m' m'' l l' l'' : ℕ∞}

section

variable (t) (h : S.Fits m l) (f : Y ⟶ S.poles)

abbrev lease := pb (S.shore t m f) (S.run h)

def target : S.lease t h f ⟶ Y :=
  pb.fst .. ≫ pb.snd ..

def board : S.lease t h f ⟶ S.ship t m f :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ S.bridge h)
    (by rw [Category.assoc]; exact pb.condition _ (S.run h))

@[reassoc (attr := simp)]
lemma board_fst : S.board t h f ≫ pb.fst .. = pb.fst .. := rfl

@[reassoc (attr := simp)]
lemma board_snd : S.board t h f ≫ pb.snd .. = pb.snd .. ≫ S.bridge h := rfl

@[reassoc (attr := simp)]
lemma board_pass : S.board t h f ≫ S.pass t m f = S.target t h f := rfl

lemma board_isPullback :
    IsPullback (S.board t h f) (pb.snd ..) (pb.snd ..) (S.bridge h) := by
  refine IsPullback.of_right ?_ rfl (pb.isPullback (S.shore t m f) (S.seat m))
  exact pb.isPullback _ _

end

abbrev sign (a : ℕ) (t : ℕ∞) (h : S.Fits m l) :=
  S.lease t h (S.coreIncl a)

/-- Compatibility of `bridge` with lowering. -/
class RoadAPI (S : Shape R) : Prop where
  cross {m m' l l' : ℕ∞} (h : S.Fits m l) (h' : S.Fits m' l')
    (hm : m ≤ m') (hl : l ≤ l') :
    S.bridge h' ≫ S.lowerTrim hm = S.forget hl ≫ S.bridge h

variable [RoadAPI S] {f : Y ⟶ S.poles} {f' : Y' ⟶ S.poles} {f'' : Y'' ⟶ S.poles}
    (h : S.Fits m l) (h' : S.Fits m' l')
    (ht : t ≤ t') (hm : m ≤ m') (hl : l ≤ l') (g : Y' ⟶ Y) (e : g ≫ f = f')

lemma cross_run : S.run h' ≫ S.descendTrim hm = S.forget hl ≫ S.run h := by
  unfold run
  rw [Category.assoc, ← S.lowerTrim_seat hm, ← Category.assoc,
    RoadAPI.cross h h' hm hl, Category.assoc]

def leaseMap (h : S.Fits m l) (h' : S.Fits m' l')
    (ht : t ≤ t') (hm : m ≤ m') (hl : l ≤ l') (g : Y' ⟶ Y) (e : g ≫ f = f') :
    S.lease t' h' f' ⟶ S.lease t h f :=
  pb.lift (pb.fst .. ≫ S.portMap ht hm g e) (pb.snd .. ≫ S.forget hl)
    (by rw [Category.assoc, Category.assoc, portMap_shore, ← Category.assoc,
      pb.condition, Category.assoc, S.cross_run h h' hm hl])

@[reassoc (attr := simp)] lemma leaseMap_fst :
    S.leaseMap h h' ht hm hl g e ≫ pb.fst .. = pb.fst .. ≫ S.portMap ht hm g e := rfl

@[reassoc (attr := simp)] lemma leaseMap_snd :
    S.leaseMap h h' ht hm hl g e ≫ pb.snd .. = pb.snd .. ≫ S.forget hl := rfl

@[reassoc (attr := simp)] lemma leaseMap_target :
    S.leaseMap h h' ht hm hl g e ≫ S.target t h f = S.target t' h' f' ≫ g := rfl

@[reassoc (attr := simp)] lemma leaseMap_board :
    S.leaseMap h h' ht hm hl g e ≫ S.board t h f =
      S.board t' h' f' ≫ S.shipMap ht hm g e :=
  pb.hom_ext (by simp) (by simp [RoadAPI.cross h h' hm hl])

@[simp] lemma leaseMap_id :
    S.leaseMap h h (le_refl t) le_rfl le_rfl (𝟙 _) (Category.id_comp f) = 𝟙 _ :=
  pb.hom_ext (by simp) (by
    have eq : S.forget (le_refl l) = 𝟙 _ := Space.hom_ext fun _ x => forget_refl x
    simp [eq])

@[reassoc] lemma leaseMap_leaseMap (h'' : S.Fits m'' l'')
    (ht' : t' ≤ t'') (hm' : m' ≤ m'') (hl' : l' ≤ l'') (g' : Y'' ⟶ Y') (e' : g' ≫ f' = f'') :
    S.leaseMap h' h'' ht' hm' hl' g' e' ≫ S.leaseMap h h' ht hm hl g e =
      S.leaseMap h h'' (ht.trans ht') (hm.trans hm') (hl.trans hl')
        (g' ≫ g) (by simp [e,e']) :=
  pb.hom_ext (by simp [portMap_portMap]) (by
    have eq : S.forget hl' ≫ S.forget hl = S.forget (hl.trans hl') :=
      Space.hom_ext fun _ x => forget_forget x hl' hl
    simp [eq])

abbrev lowerLease (h : S.Fits m l) (h' : S.Fits m' l')
    (ht : t ≤ t') (hm : m ≤ m') (hl : l ≤ l') (f : Y ⟶ S.poles) :=
  S.leaseMap h h' ht hm hl (𝟙 _) (Category.id_comp f)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
