module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VTrim
public import OAI.NumberTheory.Langlands.LatticeModifications.Branch

/-!
# Markings on the hall

* `plate`: product of marking spaces × auxiliary.
* `port`: restriction by a family mapping to `poles`; `shore` is the atlas map;
  `dock` the map forgetting trimming and marking data (retains family and bases).
* `ship`: based version over standard lattices.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R) {Y Y' Y'' : Space R.k} {t t' t'' m m' m'' : ℕ∞}

def PortRange (a : ℕ) (t m : ℕ∞) : Prop :=
  ∀ i, MarkRange (S.profile i).word a t m

abbrev plate (t m : ℕ∞) :=
  S.hall fun i => uBranch R.p R.k R.σ (S.profile i).word t m

def front (t m : ℕ∞) : S.plate t m ⟶ S.uTrim m :=
  S.hallMap fun _ => uBranch.atlas ..

def result (t m : ℕ∞) : S.plate t m ⟶ S.poles :=
  S.hallMap fun _ => uBranch.result ..

@[reassoc (attr := simp)]
lemma front_snd (t m : ℕ∞) : S.front t m ≫ prod.snd = prod.snd := rfl

@[reassoc (attr := simp)]
lemma result_snd (t m : ℕ∞) : S.result t m ≫ prod.snd = prod.snd := rfl

def lowerPlate (ht : t ≤ t') (hm : m ≤ m') :
    S.plate t' m' ⟶ S.plate t m :=
  S.hallMap fun _ => uBranch.lower _ _ _ _ ht hm

@[reassoc (attr := simp)]
lemma lowerPlate_front (ht : t ≤ t') (hm : m ≤ m') :
    S.lowerPlate ht hm ≫ S.front t m = S.front t' m' ≫ S.descendTrim hm := rfl

@[reassoc (attr := simp)]
lemma lowerPlate_result (ht : t ≤ t') (hm : m ≤ m') :
    S.lowerPlate ht hm ≫ S.result t m = S.result t' m' := rfl

@[simp]
lemma lowerPlate_refl : S.lowerPlate (le_refl t) (le_refl m) = 𝟙 _ := by
  simp [lowerPlate]

@[reassoc (attr := simp)]
lemma lowerPlate_lowerPlate (ht : t ≤ t') (hm : m ≤ m') (ht' : t' ≤ t'') (hm' : m' ≤ m'') :
    S.lowerPlate ht' hm' ≫ S.lowerPlate ht hm = S.lowerPlate (ht.trans ht') (hm.trans hm') := by
  simp [lowerPlate,hallMap_comp]

section

variable (t m) (f : Y ⟶ S.poles)

abbrev port := pb (S.result t m) f

def shore : S.port t m f ⟶ S.uTrim m :=
  pb.fst .. ≫ S.front t m

def dock : S.port t m f ⟶ Y ×ₛ R.bases :=
  prod.lift (pb.snd ..) (S.shore t m f ≫ S.foot m)

@[reassoc (attr := simp)]
lemma dock_fst : S.dock t m f ≫ prod.fst = pb.snd .. := rfl

@[reassoc (attr := simp)]
lemma dock_snd : S.dock t m f ≫ prod.snd = S.shore t m f ≫ S.foot m := rfl

end

variable {f : Y ⟶ S.poles} {f' : Y' ⟶ S.poles} {f'' : Y'' ⟶ S.poles}
    (ht : t ≤ t') (hm : m ≤ m') (g : Y' ⟶ Y) (eq : g ≫ f = f')

def portMap (ht : t ≤ t') (hm : m ≤ m') (g : Y' ⟶ Y) (eq : g ≫ f = f') :
    S.port t' m' f' ⟶ S.port t m f :=
  pb.lift (pb.fst .. ≫ S.lowerPlate ht hm) (pb.snd .. ≫ g)
    (by simp only [Category.assoc, lowerPlate_result, eq, pb.condition])

@[reassoc (attr := simp)] lemma portMap_fst :
    S.portMap ht hm g eq ≫ pb.fst .. = pb.fst .. ≫ S.lowerPlate ht hm := rfl

@[reassoc (attr := simp)] lemma portMap_snd :
    S.portMap ht hm g eq ≫ pb.snd .. = pb.snd .. ≫ g := rfl

@[reassoc (attr := simp)] lemma portMap_shore :
    S.portMap ht hm g eq ≫ S.shore t m f = S.shore t' m' f' ≫ S.descendTrim hm := rfl

@[reassoc (attr := simp)] lemma portMap_dock :
    S.portMap ht hm g eq ≫ S.dock t m f = S.dock t' m' f' ≫ prod.map g (𝟙 _) := rfl

@[simp] lemma portMap_id :
    S.portMap (le_refl t) (le_refl m) (𝟙 _) (Category.id_comp f) = 𝟙 _ :=
  pb.hom_ext (by simp) (by simp)

variable (ht' : t' ≤ t'') (hm' : m' ≤ m'') (g' : Y'' ⟶ Y') (eq' : g' ≫ f' = f'')

@[reassoc] lemma portMap_portMap :
    S.portMap ht' hm' g' eq' ≫ S.portMap ht hm g eq =
      S.portMap (ht.trans ht') (hm.trans hm') (g' ≫ g) (by simp [eq, eq']) :=
  pb.hom_ext (by simp) (by simp)

abbrev lowerPort (ht : t ≤ t') (hm : m ≤ m') (f : Y ⟶ S.poles) :=
  S.portMap ht hm (𝟙 _) (Category.id_comp f)

section

variable (t m) (u : Y ⟶ S.poles)

abbrev ship := pb (S.shore t m u) (S.seat m)

def pass : S.ship t m u ⟶ Y :=
  pb.fst .. ≫ pb.snd ..

@[reassoc] lemma ship_dock :
    pb.fst _ (S.seat m) ≫ S.dock t m u =
      S.pass t m u ≫ prod.lift (𝟙 _) (toPt Y ≫ R.standard) :=
  prod.hom_ext rfl (by
    simp
    rw [← Category.assoc, pb.condition, Category.assoc, seat_foot]
    rfl)

lemma ship_isPullback : IsPullback (pb.fst ..) (S.pass t m u) (S.dock t m u)
    (prod.lift (𝟙 _) (toPt Y ≫ R.standard)) := by
  refine .mk' (S.ship_dock t m u) ?_ ?_
  · intro T a b e _
    apply pb.hom_ext e
    apply S.seat_ext
    rw [Category.assoc, Category.assoc, ← pb.condition,
      ← Category.assoc, ← Category.assoc, e]
  · intro T a b e
    have e₁ := congrArg (· ≫ prod.fst) e
    have e₂ := congrArg (· ≫ prod.snd) e
    simp at e₁ e₂
    let x : T ⟶ S.trim m :=
      pb.lift (a ≫ S.shore t m u) (b ≫ toPt Y) (by simpa)
    exact ⟨pb.lift a x rfl, rfl, e₁⟩

end

def shipMap (ht : t ≤ t') (hm : m ≤ m') (g : Y' ⟶ Y) (eq : g ≫ f = f') :
    S.ship t' m' f' ⟶ S.ship t m f :=
  pb.lift (pb.fst .. ≫ S.portMap ht hm g eq) (pb.snd .. ≫ S.lowerTrim hm) (by
    simp only [Category.assoc, portMap_shore, lowerTrim_seat]
    rw [← Category.assoc, pb.condition, Category.assoc])

@[reassoc (attr := simp)] lemma shipMap_fst :
    S.shipMap ht hm g eq ≫ pb.fst .. = pb.fst .. ≫ S.portMap ht hm g eq := rfl

@[reassoc (attr := simp)] lemma shipMap_snd :
    S.shipMap ht hm g eq ≫ pb.snd .. = pb.snd .. ≫ S.lowerTrim hm := rfl

@[reassoc (attr := simp)] lemma shipMap_pass :
    S.shipMap ht hm g eq ≫ S.pass t m f = S.pass t' m' f' ≫ g := rfl

@[simp] lemma shipMap_id :
    S.shipMap (le_refl t) (le_refl m) (𝟙 _) (Category.id_comp f) = 𝟙 _ :=
  pb.hom_ext (by simp) (by simp)

@[reassoc] lemma shipMap_shipMap :
    S.shipMap ht' hm' g' eq' ≫ S.shipMap ht hm g eq =
      S.shipMap (ht.trans ht') (hm.trans hm') (g' ≫ g) (by simp [eq, eq']) :=
  pb.hom_ext (by simp [portMap_portMap]) (by simp)

abbrev lowerShip (ht : t ≤ t') (hm : m ≤ m') (f : Y ⟶ S.poles) :=
  S.shipMap ht hm (𝟙 _) (Category.id_comp f)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
