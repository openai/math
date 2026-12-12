module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.BaseChange
public import OAI.NumberTheory.Transcendence.MixedTate.MT.BettiPoint
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Restriction

/-!
# Base change of motives on Betti cohomology
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DAgm

open Cell

variable {k l : Type} [Field k] [Field l]
  {M N : DAgm k} {s : k →+* ℂ} {t : l →+* ℂ}

section

variable (u : Sp l ⟶ Sp k)

def stripBaseChange (M : DAgm k) :
    ((baseChange u).obj M).stripped ≅ M.stripped.bch u :=
  (M.cell.mapCompIso (SmFT.baseChangeFunctor u) (SmFT.forget l)).symm ≪≫
    M.cell.mapCompIso (SmFT.forget k) (SFT.baseChangeFunctor u)

def bcAlong (M : DAgm k) :
    Along ((baseChange u).obj M).stripped M.stripped u :=
  ⟨(M.stripBaseChange u).hom⟩

lemma isCart_bcAlong (M : DAgm k) : (M.bcAlong u).IsCart :=
  inferInstanceAs (IsIso (M.stripBaseChange u).hom)

private lemma switch {C : Type*} [Category* C] {X Y Z X' Y' Z' : C}
    {a : X ≅ Y} {b : X ≅ Z} {a' : X' ≅ Y'} {b' : X' ≅ Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    (ha : f ≫ a'.hom = a.hom ≫ g)
    (hb : f ≫ b'.hom = b.hom ≫ h) :
    g ≫ a'.inv ≫ b'.hom = (a.inv ≫ b.hom) ≫ h := by
  rw [← cancel_epi a.hom, ← Category.assoc, ← ha]
  simp [hb]

lemma comm_bcAlong {A B : Cell (SmFT k)} (f : A ⟶ B) :
    Along.Comm (bcAlong u ((Q k).obj A)) (bcAlong u ((Q k).obj B))
      (mapMap (SmFT.forget l) (mapMap (SmFT.baseChangeFunctor u) f))
      (mapMap (SmFT.forget k) f) := by
  rw [Along.comm_iff_hom]
  exact switch
    (mapCompIso_naturality (SmFT.baseChangeFunctor u) (SmFT.forget l) f)
    (mapCompIso_naturality (SmFT.forget k) (SFT.baseChangeFunctor u) f)

end

variable {u : k →+* l} (hu : t.comp u = s)
variable (R : Type) [Field R] (i : ℤ)

def bcB (M : DAgm k) (hu : t.comp u = s) (R : Type) [Field R] (i : ℤ) :
    M.HB s R i ≃ₗ[R] ((baseChange (Sp.map u)).obj M).HB t R i :=
  (M.isCart_bcAlong (Sp.map u)).pullBEquiv R i (Along.change_pt hu)

lemma bcB_apply (x) :
    M.bcB hu R i x = (M.bcAlong (Sp.map u)).pullB R i (Along.change_pt hu) x := rfl

lemma bcB_castB (S : Type) [Field S] [Algebra R S] (x) :
    M.bcB hu S i (M.castB s i R S x) =
      ((baseChange (Sp.map u)).obj M).castB t i R S (M.bcB hu R i x) :=
  (Along.postS_pullB i (Along.change_pt hu) _ (algebraMap R S).toAddMonoidHom x).symm

lemma bcB_actB [HBFinite] (g : Gauge t) (x) :
    M.bcB hu ℂ i (actB (Gauge.res u hu g).toBaseGauge M i x) =
      actB g.toBaseGauge ((baseChange (Sp.map u)).obj M) i (M.bcB hu ℂ i x) :=
  (Gauge.res_pullB hu g _ i x).symm

lemma bcB_pullB [BettiDescent] [CharZero R] (f : M ⟶ N) (x) :
    M.bcB hu R i (pullB s R i f x) =
      pullB t R i ((baseChange (Sp.map u)).map f) (N.bcB hu R i x) := by
  refine pullB_naturality (𝟭 _) (baseChange (Sp.map u)) s R i t R i (fun M => M.bcB hu R i) ?_ f x
  intro A B f x
  erw [Functor.id_map, baseChange_Q_map, pullB_Q, pullB_Q]
  exact ((comm_bcAlong (Sp.map u) f).pullB R i (Along.change_pt hu) x).symm

end OAI.NumberTheory.Transcendence.DAgm
