module

public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Descent for semicosimplicial complexes

`CxSh.Semi.qiso_rg_aug`:

Given an augmented semicosimplicial object in complexes of sheaves
(uniformly bounded below in vertical degree), if on stalks its
augmentation into the alternating total is a quasi-isomorphism, the
same is true after applying derived global sections levelwise. More
generally, for derived sections on U, and isomorphism through a given
degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site}
variable {X : ℕ → CxSh S} {b c i : ℤ}

namespace Tower

variable (T : Tower X)

lemma proj_qiso_on (U : Sh S)
    (h : ∀ n p, U p → ((X n).stalk p).IsGE b) (p) (x : U p) :
    (T.proj p).Qiso :=
  Cx.Hom.qiso_of_bijective _ (T.proj_bijective_on U h x)

lemma proj_qiso (h : ∀ n, (X n).IsGE b) (p) : (T.proj p).Qiso :=
  Cx.Hom.qiso_of_bijective _ (T.proj_bijective h p)

lemma isGE_tot_on (U : Sh S)
    (h : ∀ n p, U p → ((X n).stalk p).IsGE b) (p) (x : U p) :
    (T.tot.stalk p).IsGE b :=
  fun i hi =>
    have := (T.stalk p).isGE_tot (fun n => h n p x) i hi
    (T.proj_bijective_on U h x i).1.subsingleton

lemma isGE_tot (h : ∀ n, (X n).IsGE b) : T.tot.IsGE b :=
  fun p => T.isGE_tot_on (Sh.const S Unit) (fun n q _ => h n q) p ()

variable {T} {Y : ℕ → CxSh S} {T' : Tower Y}

lemma Hom.qisoLE_tot_on (f : T.Hom T') (U : Sh S)
    (hX : ∀ n p, U p → ((X n).stalk p).IsGE b)
    (hY : ∀ n p, U p → ((Y n).stalk p).IsGE c) (p) (x : U p)
    (h : ∀ n, ((f.app n).app p).QisoLE i) :
    (f.tot.app p).QisoLE i := by
  apply ((T'.proj_qiso_on U hY p x).qisoLE i).cancel_left
  rw [f.proj_tot]
  exact ((f.stalk p).qisoLE_tot h).comp ((T.proj_qiso_on U hX p x).qisoLE i)

lemma Hom.qisoLE_tot (f : T.Hom T')
    (hX : ∀ n, (X n).IsGE b)
    (hY : ∀ n, (Y n).IsGE c)
    (h : ∀ n, (f.app n).QisoLE i) :
    f.tot.QisoLE i :=
  fun p => f.qisoLE_tot_on (Sh.const S Unit) (fun n q _ => hX n q) (fun n q _ => hY n q)
    p () (fun n => h n p)

lemma Hom.qiso_tot (f : T.Hom T')
    (hX : ∀ n, (X n).IsGE b)
    (hY : ∀ n, (Y n).IsGE c)
    (h : ∀ n, (f.app n).Qiso) :
    f.tot.Qiso :=
  fun p i => f.qisoLE_tot hX hY (fun n => (h n).qisoLE i) p i le_rfl

end Tower

lemma Hom.qisoLE_section_of_qisoLE {A : CxSh S} {B : CxSh S} (f : A.Hom B) (U : Sh S)
    (h : ∀ p, U p → (f.app p).QisoLE i)
    (hA : (A.intoCochains U).QisoLE i) (hB : (B.intoCochains U).QisoLE i) :
    (f.onSection U).QisoLE i :=
  hB.cancel_left (by rw [f.intoCochains]; exact (f.qisoLE_onCochains U h).comp hA)

namespace Semi

variable (F : Semi X)

/-- Degreewise in the semicosimplicial direction. -/
@[implicit_reducible]
def god : Semi (fun n => (X n).god) where
  face j := (F.face j).god
  face_face h := by rw [← CxSh.Hom.god_comp, ← CxSh.Hom.god_comp, F.face_face h]

/-- Definitionally `F.god.sec U`, up to unfolding `Hom.onCochains`. -/
@[implicit_reducible]
def cochains (U : Sh S) : Cx.Semi (fun n => (X n).cochains U) where
  face j := (F.face j).onCochains U
  face_face h := (F.god.sec U).face_face h

/-- Definitionally `F.cochains (Sh.const S Unit)`, up to unfolding `Hom.rg`. -/
@[implicit_reducible]
def rg : Cx.Semi (fun n => (X n).Rsections) where
  face j := (F.face j).rg
  face_face h := (F.cochains (Sh.const S Unit)).face_face h

def augment : F.Hom F.god where
  app n := (X n).augment
  comm j := (F.face j).augment.symm

section
variable {K : Type*} [Ring K] [∀ n, (X n).Scalar K] [F.IsLinear K]

instance : F.god.IsLinear K where
  linear j := (F.linear_face j).god

instance (U : Sh S) : (F.cochains U).IsLinear K where
  linear j := (F.linear_face j).onCochains U

instance : F.rg.IsLinear K where
  linear j := (F.linear_face j).rg

end

lemma augment_tot_qiso_on (U : Sh S)
    (h : ∀ n p, U p → ((X n).stalk p).IsGE b) (p) (x : U p) :
    (F.augment.tot.app p).Qiso :=
  fun i => F.augment.tower.qisoLE_tot_on U h (fun n => (X n).isGE_god_on U (h n)) p x
    (fun n => ((X n).augment_qiso_on U (h n) x).qisoLE i) i le_rfl

lemma augment_tot_qiso (h : ∀ n, (X n).IsGE b) : F.augment.tot.Qiso :=
  F.augment.tower.qiso_tot h (fun n => (h n).god)
    (fun n => (X n).augment_qiso (h n).boundedBelow)

lemma skySplit_god_tot (i) : (F.god.tot.term i).SkySplit :=
  F.god.tower.skySplit_term i fun n => (X n).skySplit_god _

lemma god_tot_into_qiso (U : Sh S)
    (h : ∀ n p, U p → ((X n).stalk p).IsGE b) :
    (F.god.tot.intoCochains U).Qiso :=
  F.god.tot.intoCochains_qiso_local U
    (F.god.tower.isGE_tot_on U (fun n => (X n).isGE_god_on U (h n)))
    (fun i => (F.skySplit_god_tot i).exactOn U)

/-!
Thus to compare derived sections of the total with total of derived
sections, just take

* `F.augment.tot.onCochains U`,
* `F.god.tot.intoCochains U` backwards,
* `F.god.unpack U`,

all quasi-isomorphisms.
-/

variable {A : CxSh S} {a : A.Hom (X 0)}

lemma IsAug.god {F : Semi X} (ha : F.IsAug a) : F.god.IsAug a.god :=
  show ((F.face 0).god).comp a.god = (F.face 1).god.comp a.god by
    rw [← CxSh.Hom.god_comp, ← CxSh.Hom.god_comp]
    exact congrArg CxSh.Hom.god ha

lemma IsAug.cochains {F : Semi X} (ha : F.IsAug a) (U : Sh S) :
    (F.cochains U).IsAug (a.onCochains U) :=
  ha.god.sec U

lemma IsAug.rg {F : Semi X} (ha : F.IsAug a) : F.rg.IsAug a.rg :=
  ha.cochains _

lemma augment_aug (ha : F.IsAug a) :
    (F.god.aug _ ha.god).comp A.augment = F.augment.tot.comp (F.aug a ha) :=
  F.augment.map_aug ha ha.god A.augment a.augment.symm

lemma unpack_qiso (U : Sh S) : (F.unpack U).Qiso :=
  Cx.Hom.qiso_of_bijective _ (F.unpack_bijective U)

lemma qisoLE_cochains_aug (ha : F.IsAug a) (U : Sh S)
    (hA : ∀ p, U p → (A.stalk p).IsGE c)
    (hX : ∀ n p, U p → ((X n).stalk p).IsGE b)
    (h : ∀ p, U p → ((F.stalk p).aug _ (ha.stalk p)).QisoLE i) :
    ((F.cochains U).aug _ (ha.cochains U)).QisoLE i := by
  change ((F.god.sec U).aug _ (ha.god.sec U)).QisoLE i
  rw [← unpack_aug ha.god]
  refine ((F.god.unpack_qiso U).qisoLE i).comp ?_
  have hA' := A.god.intoCochains_qiso_local U (A.isGE_god_on U hA)
    (fun j => (A.skySplit_god j).exactOn U)
  refine CxSh.Hom.qisoLE_section_of_qisoLE _ _ ?_ (hA'.qisoLE i)
    ((F.god_tot_into_qiso U hX).qisoLE i)
  intro p x
  apply ((A.augment_qiso_on U hA x).qisoLE i).cancel_right
  have w := congrArg (fun f => f.app p) (F.augment_aug ha)
  change Cx.Hom.comp _ _ = Cx.Hom.comp _ _ at w
  rw [w]
  refine ((F.augment_tot_qiso_on U hX p x).qisoLE i).comp ?_
  apply ((F.tower.proj_qiso_on U hX p x).qisoLE i).cancel_left
  rw [proj_aug]
  exact h p x

lemma qiso_cochains_aug (ha : F.IsAug a) (U : Sh S)
    (hA : ∀ p, U p → (A.stalk p).IsGE c)
    (hX : ∀ n p, U p → ((X n).stalk p).IsGE b)
    (h : ∀ p, U p → ((F.stalk p).aug _ (ha.stalk p)).Qiso) :
    ((F.cochains U).aug _ (ha.cochains U)).Qiso :=
  fun i => F.qisoLE_cochains_aug ha U hA hX (fun p x => (h p x).qisoLE i) i le_rfl

lemma qisoLE_rg_aug (ha : F.IsAug a)
    (hA : A.BoundedBelow) (hX : ∀ n, (X n).IsGE b)
    (h : ∀ p, ((F.stalk p).aug _ (ha.stalk p)).QisoLE i) :
    (F.rg.aug a.rg ha.rg).QisoLE i := by
  obtain ⟨_,hA⟩ := hA
  exact F.qisoLE_cochains_aug ha (Sh.const S Unit) (fun p _ => hA p)
    (fun n p _ => hX n p) (fun p _ => h p)

lemma qiso_rg_aug (ha : F.IsAug a)
    (hA : A.BoundedBelow) (hX : ∀ n, (X n).IsGE b)
    (h : ∀ p, ((F.stalk p).aug _ (ha.stalk p)).Qiso) :
    (F.rg.aug a.rg ha.rg).Qiso :=
  fun i => F.qisoLE_rg_aug ha hA hX (fun p => (h p).qisoLE i) i le_rfl

end Semi
end OAI.NumberTheory.Transcendence.CxSh
