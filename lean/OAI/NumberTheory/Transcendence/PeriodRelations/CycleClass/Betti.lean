module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Total
public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip


@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {k : Type} [CommRing k] (s : k →+* ℂ) (R : Type) [CommRing R]

/-- Singular cohomology on complex points, as graded cohomology. -/
@[implicit_reducible] def betti : Coh k R where
  g X i := Betti.cohom R (X.pt (Sp.pt s)) i
  one X := Betti.constClass (X.pt (Sp.pt s)) 1
  cup _ := Betti.cupH
  one_cup _ := Betti.one_cupH
  assoc _ := Betti.cupH_assoc
  comm _ := Betti.cupH_comm
  pull f := Betti.pullH R (f.an (Sp.pt s))

namespace betti

variable {X Y : SchFT k} {i j n : ℤ}

lemma one_eq (X : SchFT k) : (betti s R).one X = Betti.constClass (X.pt (Sp.pt s)) 1 := rfl

lemma cup_eq (X : SchFT k) (h : i+j=n) : (betti s R).cup X h = Betti.cupH h := rfl

lemma pull_eq (f : X ⟶ Y) (i : ℤ) :
    (betti s R).pull f i = Betti.pullH R (f.an (Sp.pt s)) i := rfl

lemma law (good : SchFT k → Prop) : (betti s R).Law good where
  pull_id _ _ := by rw [pull_eq, SFT.id_an, Betti.pullH_id]
  pull_comp _ _ _ _ _ _ := by rw [pull_eq, SFT.comp_an, Betti.pullH_comp]; rfl
  pull_one _ _ _ := Betti.pullH_constClass ..
  pull_cup _ _ _ := Betti.pullH_cupH _

variable {R} {S T : Type} [CommRing S] [CommRing T]
variable (X) (σ : R →+* S)

/-- Change of coefficients in Betti cohomology. -/
def post (i : ℤ) :
    (betti s R).g X i →ₛₗ[σ] (betti s S).g X i :=
  Betti.postH _ σ.toSemilinearMap i

lemma post_eq (i : ℤ) :
    post s X σ i = Betti.postH _ σ.toSemilinearMap i := rfl

lemma post_algebraMap [Algebra R S] (x : (betti s R).g X i) :
    post s X (algebraMap R S) i x = Betti.extendH _ S _ i x := rfl

lemma post_conj (x : (betti s ℂ).g X i) :
    post s X (starRingEnd ℂ) i x = Betti.conjH _ i x := rfl

lemma post_id (x : (betti s R).g X i) :
    post s X (RingHom.id R) i x = x := by
  change Betti.extendH _ R _ i x = x
  rw [Betti.extendH_self]

lemma post_comp (τ : S →+* T) (x : (betti s R).g X i) :
    post s X (τ.comp σ) i x = post s X τ i (post s X σ i x) := by
  let : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  exact LinearMap.congr_fun (Betti.postH_comp (X := X.pt (Sp.pt s)) (ρ := τ.comp σ)
    τ.toSemilinearMap σ.toSemilinearMap i) x

lemma post_one :
    post s X σ 0 ((betti s R).one X) = (betti s S).one X := by
  rw [one_eq, one_eq, post_eq, Betti.postH_constClass]
  exact congrArg (Betti.constClass _) (map_one σ)

lemma post_cup (h : i+j=n) (x : (betti s R).g X i) (y : (betti s R).g X j) :
    post s X σ n ((betti s R).cup X h x y) =
      (betti s S).cup X h (post s X σ _ x) (post s X σ _ y) :=
  Betti.postH_cupH σ ..

variable {X} in
lemma post_pull (f : X ⟶ Y) (x : (betti s R).g Y i) :
    post s X σ _ ((betti s R).pull f i x) = (betti s S).pull f i (post s Y σ _ x) :=
  Betti.postH_pullH ..

lemma post_maps : Coh.Maps (fun i => (post s X σ i).toAddMonoidHom) where
  one := post_one s X σ
  cup := post_cup s X σ

def postTotal :
    (betti s R).Total X →ₛₗ[σ] (betti s S).Total X where
  __ := Coh.mapTotal fun i => (post s X σ i).toAddMonoidHom
  map_smul' r x := by ext i; simp

@[simp] lemma proj_postTotal (i : ℤ) (x : (betti s R).Total X) :
    (betti s S).proj X i (postTotal s X σ x) = post s X σ i ((betti s R).proj X i x) :=
  Coh.proj_mapTotal (fun i => (post s X σ i).toAddMonoidHom) i x

@[simp] lemma postTotal_incl (x : (betti s R).g X i) :
    postTotal s X σ ((betti s R).incl X i x) =
      (betti s S).incl X i (post s X σ i x) :=
  Coh.mapTotal_incl (fun i => (post s X σ i).toAddMonoidHom) x

lemma postTotal_one : postTotal s X σ 1 = 1 :=
  (post_maps s X σ).mapTotal_one

lemma postTotal_mul (x y : (betti s R).Total X) :
    postTotal s X σ (x*y) = postTotal s X σ x * postTotal s X σ y :=
  (post_maps s X σ).mapTotal_mul x y

variable {X} in
lemma postTotal_pull (f : X ⟶ Y) (x : (betti s R).Total Y) :
    postTotal s X σ ((betti s R).pullTotal f x) =
      (betti s S).pullTotal f (postTotal s Y σ x) := by
  ext; simp [post_pull]

lemma postTotal_comp (τ : S →+* T) (x : (betti s R).Total X) :
    postTotal s X (τ.comp σ) x = postTotal s X τ (postTotal s X σ x) := by
  ext; simp [post_comp]

lemma postTotal_id (x : (betti s R).Total X) :
    postTotal s X (RingHom.id R) x = x := by
  ext; simp [post_id]

end betti

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
