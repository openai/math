module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.MoreSite
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreDiagonal

/-!
# Tile systems for the line test

Here a tile is a smooth base with a map to projective space in a fixed
coordinate chart. A Cell on tiles resolving projective space can carry
the tautological line. We prove the Segre formula on any such resolution
provided compatible maps to resolutions of larger projective spaces.

For this we use two probes: the projective bundle of the plain coordinate
summand and that of the tautological summand. Although projectively
trivial, the latter is compatible with an embedding into a higher-rank
trivial bundle; in coordinates this is a graph of Segre type. This
reduces us exactly to the probe criterion in `Diagonal`.

Finally we introduce a lattice of compatible families of opens in the tower
P⁰ ⊆ P¹ ⊆ ..., with generators (charts). Tiles are available for lattice
elements below one generator. So we reduce the construction of a line
test as required to a Mayer–Vietoris resolution task on this lattice
(`PTower.Stair`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory MonoidalCategory AlgebraicGeometry Matrix LB Cell

variable {k : Type} [Field k] {α β : Type} [Fintype α] [Fintype β]

namespace TileLaw

abbrev B (X : SmFT k) : BMat k (Fin 1) := ⟨X⟩

variable {X Y Z : SmFT k}

abbrev coeff (f : B X ⟶ B Y) := f.mat 0 0

lemma coeff_id : coeff (𝟙 (B X)) = 1 := rfl

lemma coeff_comp (f : B X ⟶ B Y) (g : B Y ⟶ B Z) :
    coeff (f ≫ g) = funMap f.base.base (coeff g) * coeff f := by
  rw [coeff,BMat.comp_mat,Units.val_mul,mul_apply,Fin.sum_univ_one]
  rfl

variable {γ : Type} [Fintype γ]
variable {x : Tile α X.toSFT} {y : Tile β Y.toSFT} {z : Tile γ Z.toSFT}

def Related (x : Tile α X.toSFT) (y : Tile β Y.toSFT) (e : α → β)
    (f : B X ⟶ B Y) : Prop :=
  ∀ i, funMap f.base.base (y.vec (e i)) * coeff f = x.vec i

variable {e : α → β} {d : β → γ}

lemma Related.rfl : Related x x id (𝟙 (B X)) := fun _ => mul_one _

lemma Related.comp {f : B X ⟶ B Y} {g : B Y ⟶ B Z}
    (h : Related x y e f) (h' : Related y z d g) : Related x z (d ∘ e) (f ≫ g) := by
  intro i
  rw [coeff_comp,← h,← h',map_mul,mul_assoc]
  rfl

lemma Related.unique {f g : B X ⟶ B Y} (h : Related x y e f) (h' : Related x y e g)
    (b : f.base = g.base) : f = g := by
  apply BMat.Hom.ext b
  have c : coeff f = coeff g :=
    x.ratio_unique _ _ _ h (fun i => by rw [b]; exact h' _)
  apply Units.ext
  ext i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  exact c

variable (x y) (f : X ⟶ Y) (b : α ↪ β)
variable (h : f.base ≫ y.pt = x.pt ≫ PSpace.relEmb _ b)

def arrow (h : f.base ≫ y.pt = x.pt ≫ PSpace.relEmb _ b) : B X ⟶ B Y :=
  ⟨f,Units.map (Matrix.scalar (Fin 1)).toMonoidHom (x.ratio_push y f.base b h).choose⟩

lemma related : Related x y b (arrow x y f b h) := by
  have : coeff (arrow x y f b h) =
      ((x.ratio_push y f.base b h).choose : funcs _) := rfl
  intro i
  rw [this]
  exact (x.ratio_push y f.base b h).choose_spec i

end TileLaw

structure Tiles (k : Type) [Field k] (C : Type*) [Category* C] (α : Type) [Fintype α] where
  sm : C ⥤ SmFT k
  tile (X : C) : Tile α (sm.obj X).toSFT
  naturality {X Y} (f : X ⟶ Y) : (sm.map f).base ≫ (tile Y).pt = (tile X).pt

variable {C : Type*} [Category* C]

namespace Tiles

open TileLaw

variable (T : Tiles k C α) (U : Tiles k C β) {X Y : C}

abbrev d : C ⥤ SchFT k := T.sm ⋙ SmFT.forget k

abbrev Bmap (f : X ⟶ Y) :=
  arrow (T.tile X) (T.tile Y) (T.sm.map f) (.refl α) (by
    rw [PSpace.relEmb_refl,Category.comp_id,T.naturality])

lemma Bmap_rel (f : X ⟶ Y) : Related (T.tile X) (T.tile Y) id (T.Bmap f) :=
  related _ _ _ (.refl α) _

@[implicit_reducible]
def line : C ⥤ BMat k (Fin 1) where
  obj X := B (T.sm.obj X)
  map f := T.Bmap f
  map_id _ := (T.Bmap_rel _).unique Related.rfl (T.sm.map_id _)
  map_comp f g := (T.Bmap_rel _).unique ((T.Bmap_rel f).comp (T.Bmap_rel g)) (T.sm.map_comp f g)

def change (e : α ↪ β) (c : T.sm ⟶ U.sm)
    (h : ∀ X, (c.app X).base ≫ (U.tile X).pt = (T.tile X).pt ≫ PSpace.relEmb _ e) :
    T.line ⟶ U.line where
  app X := arrow (T.tile X) (U.tile X) (c.app X) e (h X)
  naturality X Y f :=
    ((T.Bmap_rel f).comp (related _ _ _ _ (h Y))).unique
      ((related _ _ _ _ (h X)).comp (U.Bmap_rel f)) (c.naturality f)

abbrev L (A : Cell C) := A.map T.line
abbrev TestMap (A : Cell C) := unsm (under (T.L A)) ⟶ PS k α

variable {A A' : Cell C}

def Covers (q : T.TestMap A) : Prop :=
  ∀ i, A.deg i = 0 → Entry q i () (T.tile (A.X i)).pt

end Tiles

variable {A A' A'' : Cell C}

lemma row_ext0 {f g : A ⟶ A'} (z : ∀ j, A'.deg j = 0)
    (h : ∀ i, A.deg i = 0 → ∀ j, f.f i j = g.f i j) : f = g := by
  ext i j
  by_cases a : A.deg i = 0
  · exact h i a j
  · rw [← z j] at a
    rw [f.f_deg _ _ a,g.f_deg _ _ a]

def Clear0 (f : A ⟶ A') : Prop :=
  ∀ i, A.deg i = 0 → ∃ j, A'.deg j = 0 ∧ ∃ a, Entry f i j a

lemma Clear0.id (A : Cell C) : Clear0 (𝟙 A) := fun i hi => ⟨i,hi,_,Entry.id i⟩

lemma Clear0.comp {f : A ⟶ A'} {g : A' ⟶ A''} (hf : Clear0 f) (hg : Clear0 g) :
    Clear0 (f ≫ g) := by
  intro i hi
  obtain ⟨j,hj,_,ha⟩ := hf i hi
  obtain ⟨l,hl,_,hb⟩ := hg j hj
  exact ⟨l,hl,_,ha.comp hb⟩

lemma Clear0.map {D : Type*} [Category* D] {f : A ⟶ A'} (hf : Clear0 f) (G : C ⥤ D) :
    Clear0 (mapMap G f) := by
  intro i hi
  obtain ⟨j,hj,_,ha⟩ := hf i hi
  exact ⟨j,hj,_,ha.map G⟩

namespace Tiles
variable (T : Tiles k C α)

lemma enlarge (U : Tiles k C β) (e : α ↪ β) (c : T.sm ⟶ U.sm)
    (h : ∀ X, (c.app X).base ≫ (U.tile X).pt = (T.tile X).pt ≫ PSpace.relEmb _ e)
    {q : T.TestMap A} (hq : T.Covers q) {q' : U.TestMap A'} (hq' : U.Covers q')
    {f : A ⟶ A'} (hf : Clear0 f) :
    ∃ g : T.L A ⟶ U.L A', unsmMap (underMap g) ≫ q' = q ≫ PSMap k e := by
  let s := T.change U e c h
  refine ⟨A.mapTrans s ≫ mapMap U.line f,row_ext0 (fun _ => rfl) ?_⟩
  intro i hi l
  obtain ⟨j,hj,a,ha⟩ := hf i hi
  have cg := ((Entry.trans A s i).comp (ha.map U.line))
  refine (((cg.map (BMat.forget k _)).map (SmFT.forget k)).comp (hq' j hj)).same
    ((hq i hi).comp (Entry.singleMap _)) l ?_
  change ((c.app _).base ≫ (U.sm.map a).base) ≫ _ = _
  rw [Category.assoc,U.naturality,h]

variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
variable {V : C ⥤ LB k}

abbrev many (t : Finset ι) := T.line ⋙ (BMat.Rho.diag t).push ⋙ ofB k ι

abbrev plainMany (γ : Type) [Fintype γ] [DecidableEq γ] := T.d ⋙ plain k γ

lemma many_mat (t : Finset ι) {X Y} (f : X ⟶ Y) :
    ((T.many t).map f).mat =
      diagonal (fun j => if j ∈ t then TileLaw.coeff (T.line.map f) else 1) :=
  BMat.Rho.diag_val ..

lemma many_arrow {t : Finset ι} (a : V ⟶ T.many t) (A : Cell C) :
    ∃ g : A.map V ⟶ repeated (T.L A) t, ∀ i, Entry g i i (a.app (A.X i)) := by
  let D := (BMat.Rho.diag t).push (k := k)
  let E := ofB k ι
  refine ⟨A.mapTrans a ≫ (A.mapCompIso T.line (D ⋙ E)).hom ≫
    ((T.L A).mapCompIso D E).hom, fun i => ?_⟩
  refine ((Entry.trans A a i).comp ((Entry.compIso A T.line (D ⋙ E) i).comp
    (Entry.compIso (T.L A) D E i))).cong ?_
  erw [Category.comp_id,Category.comp_id]

def totalIso (A : Cell C) : A.map T.d ≅ unsm (under (T.L A)) :=
  A.mapCompIso T.line ((BMat.forget k _) ⋙ SmFT.forget k) ≪≫
    (T.L A).mapCompIso _ _

lemma total_entry (A : Cell C) (i) : Entry (T.totalIso A).hom i i (𝟙 (T.d.obj (A.X i))) :=
  ((Entry.compIso A T.line ((BMat.forget k _) ⋙ SmFT.forget k) i).comp
    (Entry.compIso (T.L A) _ _ i)).cong (Category.comp_id _)

variable {q : T.TestMap A} (cover : T.Covers q)

include cover in
lemma plain_arrow (a : V ⟶ T.plainMany γ) :
    ∃ g : A.map V ⟶ trivialize γ (PS k α),
      ∀ i, A.deg i = 0 → Entry g i ()
        (a.app (A.X i) ≫ (plain k γ).map (T.tile (A.X i)).pt) := by
  refine ⟨A.mapTrans a ≫ (A.mapCompIso T.d (plain k γ)).hom ≫
    trivializeMap γ ((T.totalIso A).hom ≫ q), fun i hi => ?_⟩
  refine ((Entry.trans A a i).comp ((Entry.compIso A T.d (plain k γ) i).comp
    (((T.total_entry A i).comp (cover i hi)).map (plain k γ)))).cong ?_
  erw [Category.id_comp, Category.id_comp]

variable (β) in
abbrev FrameIso (V : C ⥤ LB k) :=
  V ⋙ proj k ≅ T.d ⋙ Prod.sectL _ (projSp k β) ⋙ MonoidalCategory.tensor _

lemma frame_arrow (A : Cell C) (e : T.FrameIso β V) :
    ∃ p : project (A.map V) ≅ A.map T.d ⊗ PS k β,
      ∀ i, Entry p.hom i (i, ()) (e.hom.app (A.X i)) := by
  let z := projSp k β
  let tr := MonoidalCategory.tensor (SchFT k)
  let right := Prod.sectL _ z ⋙ tr
  refine ⟨(A.mapCompIso V (proj k)).symm ≪≫ A.mapNatIso e ≪≫
    A.mapCompIso T.d right ≪≫ (tensorSingleRight tr _ z).symm,
    fun i => ?_⟩
  have h : Entry (tensorSingleRight tr (A.map T.d) z).inv i
      (i, ()) (𝟙 (T.d.obj (A.X i) ⊗ z)) :=
    (tensorSingleRight_inv_spot _ (A.map T.d) z i).toRow
  refine ((Entry.compIsoInv A V (proj k) i).comp ((Entry.trans A e.hom i).comp
    ((Entry.compIso A T.d right i).comp h))).cong ?_
  erw [Category.id_comp,Category.id_comp,Category.comp_id]

variable {s : k →+* ℂ}

include cover in
lemma frame_test [KunB] (e : T.FrameIso β V)
    (inj : ∀ i, Function.Injective (res s i q)) :
    ∃ p : project (A.map V) ⟶ PS k α ⊗ PS k β,
      (∀ i, Function.Injective (res s i p)) ∧
      ∀ i, A.deg i = 0 →
        Entry p i ((), ())
          (e.hom.app (A.X i) ≫ SFT.prodMap (T.tile (A.X i)).pt (𝟙 _)) := by
  obtain ⟨f,hf⟩ := T.frame_arrow A e
  refine ⟨f.hom ≫ (((T.totalIso A).hom ≫ q) ⊗ₘ 𝟙 _),?_,fun i hi => ?_⟩
  · intro i x y h
    rw [res_comp,res_comp] at h
    refine pullB_tensorHom_injective _ _ _ _ ?_ ?_ i ((res_iso s f i).1 h)
    · intro j u v h'
      rw [← res, res_comp,res_comp] at h'
      exact inj j ((res_iso ..).1 h')
    · exact fun j => (res_iso s (Iso.refl _) j).1
  · have iq := ((T.total_entry A i).comp (cover i hi)).cong (Category.id_comp _)
    exact (hf i).comp (iq.tensor (Entry.id _))

include cover in
lemma probe [KunB] (inj : ∀ i, Function.Injective (res s i q)) {t : Finset ι}
    {g : PS k α ⊗ PS k β ⟶ PS k α ⊗ PS k γ}
    (g0 : (projSp k α).prod (projSp k β) ⟶ (projSp k α).prod (projSp k γ))
    (eg : Entry g ((), ()) ((), ()) g0)
    (a : V ⟶ T.many t) (b : V ⟶ T.plainMany γ) (e : T.FrameIso β V)
    (base_eq : ∀ X, (a.app X).base = (b.app X).base)
    (frame_eq : ∀ X, (proj k).map (b.app X) ≫ Tile.frameHom γ _ ≫
        SFT.prodMap (T.tile X).pt (𝟙 _) =
      e.hom.app X ≫ SFT.prodMap (T.tile X).pt (𝟙 _) ≫ g0) :
    IsProbe s (HP.floorMap t q) g := by
  obtain ⟨m,hm⟩ := T.many_arrow a A
  obtain ⟨n,hn⟩ := T.plain_arrow cover b
  obtain ⟨p,hp,ep⟩ := T.frame_test cover e inj
  refine ⟨_,m,n,p,row_ext0 (fun _ => rfl) ?_,row_ext0 (fun _ => rfl) ?_,hp⟩
  · intro i hi j
    refine (((hm i).map (base k)).comp
      ((floorIso_entry (T.L A) t i).comp (cover i hi))).same
      (((hn i hi).map (base k)).comp (groundPlain_entry γ (PS k α) ())) j ?_
    erw [Category.id_comp,Category.comp_id]
    change (a.app (A.X i)).base ≫ _ = _
    erw [base_eq]
    rfl
  · intro i hi j
    refine (((hn i hi).map (proj k)).comp (plainFrame_entry γ (PS k α) ())).same
      ((ep i hi).comp eg) j ?_
    erw [Functor.map_comp,Category.assoc,
      frame_one (f := (plain k γ).map (T.tile (A.X i)).pt) rfl]
    refine Eq.trans ?_ (Category.assoc ..).symm
    exact frame_eq _

variable [DecidableEq β]
open PSpace

set_option backward.isDefEq.respectTransparency false in
lemma enter_square (e : β ↪ ι)
    {X Y : SchFT k} (f : (plain k β).obj X ⟶ (plain k β).obj Y)
    (g : (plain k ι).obj X ⟶ (plain k ι).obj Y)
    (h : f.base = g.base) (d : ι → funcs X)
    (hf : f.mat = diagonal (d ∘ e)) (hg : g.mat = diagonal d) :
    f ≫ simple (B := (plain k ι).obj Y) (𝟙 ((plain k β).obj Y).X) e =
      simple (A := (plain k β).obj X) (𝟙 ((plain k ι).obj X).X) e ≫ g := by
  refine LB.Hom.ext ((Category.comp_id _).trans (h.trans (Category.id_comp _).symm)) ?_
  rw [comp_mat,comp_mat,simple_mat,simple_mat,simple_base,map_embMat]
  change embMat (funcs X) e * (show Matrix β β (funcs X) from f.mat) =
    (show Matrix ι ι (funcs X) from g.mat) * embMat (funcs X) e
  rw [hf,hg]
  change embMat (funcs X) e * diagonal (d ∘ e) = diagonal d * embMat (funcs X) e
  ext i j
  rw [mul_diagonal,diagonal_mul,embMat_apply]
  split
  · subst i; rw [one_mul,mul_one]; rfl
  · rw [zero_mul,mul_zero]

variable (t : Finset ι)

def constantEnter (e : β ↪ ι) (h : ∀ i, e i ∉ t) : T.plainMany β ⟶ T.many t where
  app X := simple (𝟙 _) e
  naturality X Y f := enter_square e ((plain k β).map (T.d.map f)) _ rfl _ (by
      rw [plain_map_mat]
      change (1 : Matrix β β (funcs (T.d.obj X))) =
        diagonal ((fun i => if i ∈ t then TileLaw.coeff (T.line.map f) else 1) ∘ e)
      rw [← diagonal_one]
      congr 1
      funext i
      exact (ite_eq_right (h i)).symm)
    (T.many_mat t f)

variable (β) in
def constantFrame : T.FrameIso β (T.plainMany β) :=
  NatIso.ofComponents (fun X => frame ((plain k β).obj (T.d.obj X)))
    (fun f => frame_one (f := (plain k β).map (T.d.map f)) rfl)

include cover in
lemma constant_probe [KunB] (inj : ∀ i, Function.Injective (res s i q))
    (e : β ↪ ι) (h : ∀ i, e i ∉ t) :
    IsProbe s (HP.floorMap t q) (𝟙 (PS k α ⊗ PS k β)) := by
  refine T.probe cover inj (𝟙 _) (Entry.id _) (T.constantEnter t e h) (𝟙 _)
    (T.constantFrame β) (fun _ => rfl) (fun X => ?_)
  erw [NatTrans.id_app,(proj k).map_id]
  rfl

variable (β) in
abbrev graphFamily := T.many (Finset.univ : Finset β)

variable (β) in
lemma graph_mat {X Y} (f : X ⟶ Y) :
    ((T.graphFamily β).map f).mat =
      diagonal (fun _ : β => TileLaw.coeff (T.line.map f)) := by
  simpa only [Finset.mem_univ,↓reduceIte] using T.many_mat (Finset.univ : Finset β) f

def graphEnter (e : β ↪ ι) (h : ∀ i, e i ∈ t) : T.graphFamily β ⟶ T.many t where
  app _ := simple (𝟙 _) e
  naturality X Y f := enter_square (X := T.d.obj X) (Y := T.d.obj Y) e
    ((T.graphFamily β).map f) ((T.many t).map f) rfl _ ((T.graph_mat β f).trans <|
      congrArg (diagonal (n := β)) (funext fun i => (ite_eq_left (h i)).symm))
    (T.many_mat t f)

variable (β) in
def graphFrame : T.FrameIso β (T.graphFamily β) :=
  NatIso.ofComponents (fun X => frame ((plain k β).obj (T.d.obj X))) (by
    intro X Y f
    have h := proj_scalar (β := β) (X := T.d.obj X) (Y := T.d.obj Y)
      (f := (T.graphFamily β).map f) _ (T.graph_mat β f)
    exact (h =≫ (frame _).hom).trans
      (frame_one (f := (plain k β).map (T.d.map f)) rfl))

lemma μ_entry (X Y : SchFT k) : Entry (μiso X Y).hom ((), ()) () (𝟙 (X.prod Y)) :=
  (tensorSingleIso_hom_spot (MonoidalCategory.tensor _) X Y ((), ()) ()).toRow

lemma μ_inv_entry (X Y : SchFT k) : Entry (μiso X Y).inv () ((), ()) (𝟙 (X.prod Y)) :=
  ⟨tensorSingleIso_inv_f (MonoidalCategory.tensor _) X Y () ((), ()),
    fun ⟨⟨⟩,⟨⟩⟩ h => (h rfl).elim⟩

variable [DecidableEq α]

variable (β) in
def graphLift : T.graphFamily β ⟶ T.plainMany (α × β) where
  app X := (T.tile X).lift β
  naturality X _ f :=
    (T.tile X).lift_comm β _ ((T.graphFamily β).map f) _ (T.graph_mat β f)
      (T.Bmap_rel f)

include cover in
lemma graph_probe [KunB] (inj : ∀ i, Function.Injective (res s i q))
    (e : β ↪ ι) (h : ∀ i, e i ∈ t) :
    IsProbe s (HP.floorMap t q) (graphMap k α β) := by
  let g0 := SFT.pair (SFT.fst _ _) (sg k α β)
  exact T.probe cover inj g0
    ((μ_entry _ _).comp ((Entry.singleMap g0).comp (μ_inv_entry _ _)))
    (T.graphEnter t e h) (T.graphLift β) (T.graphFrame β)
    (fun _ => rfl) (fun X => (T.tile X).frame_lift β)

omit [DecidableEq α] in
include cover in
lemma formula_big [KunB] (bij : ∀ i, Function.Bijective (res s i q))
    (p : HP s) (pos : 0 < Fintype.card ι) (n : ℕ) (hn : 0 < n)
    (big : n+(Fintype.card ι-1) < Nat.card α) : p.LineFormula pos t n q := by
  classical
  exact p.lineFormula_probes pos t n hn big q (fun i => (bij i).2)
    (T.constant_probe cover t (fun i => (bij i).1) ⟨Subtype.val,Subtype.val_injective⟩
      (fun i => Finset.mem_compl.mp i.property))
    (T.graph_probe cover t (fun i => (bij i).1) ⟨Subtype.val,Subtype.val_injective⟩
      (fun i => i.property))

end Tiles

variable {D : Type*} [Category* D] (F : C ⥤ D)

lemma singleIso_entry (X : C) :
    Entry (mapSingleIso F X).hom () () (𝟙 (F.obj X)) :=
  ⟨mapSingleIso_hom_f .., fun ⟨⟩ h => (h rfl).elim⟩

def evalArrow {X : C} (p : A ⟶ Cell.single X) :
    A.map F ⟶ Cell.single (F.obj X) :=
  mapMap F p ≫ (mapSingleIso F X).hom

lemma evalArrow_entry {X : C} {p : A ⟶ Cell.single X} {i f} (h : Entry p i () f) :
    Entry (evalArrow F p) i () (F.map f) :=
  ((h.map F).comp (singleIso_entry F X)).cong (Category.comp_id _)

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry PSpace LB Cell DAgm

variable {k : Type} [Field k]

abbrev smP (k : Type) [Field k] (α : Type) [Finite α] :=
  single (SmFT.pSpace k α)

/-- Needed piece of Betti realization. -/
def Realizes (s : k →+* ℂ) : Prop :=
  ∀ {A B : Cell (SmFT k)} (f : A ⟶ B), IsIso ((Q k).map f) →
    ∀ i, Function.Bijective (res s i (unsmMap f))

namespace PTower
variable (k)

abbrev Index (n : ℕ) := Fin (n+1)
abbrev stage (n : ℕ) := SmFT.pSpace k (Index n)

variable {n m : ℕ}

def widen (h : n ≤ m) : Index n ↪ Index m := Fin.castLEEmb (Nat.succ_le_succ h)
def inc (h : n ≤ m) : stage k n ⟶ stage k m :=
  ⟨relEmb _ (widen h)⟩

def coord (n) (i : Index n) : (stage k n).X.Opens := relSnd (Index n) (Sp k) ⁻¹ᵁ chart i

def lattice : Sublattice (∀ n, (stage k n).X.Opens) where
  carrier := { U | ∀ ⦃n m⦄ (h : n ≤ m), U n ≤ (inc k h).base.hom ⁻¹ᵁ U m }
  infClosed' := fun _ hx _ hy _ _ h => inf_le_inf (hx h) (hy h)
  supClosed' := fun _ hx _ hy _ _ h => sup_le_sup (hx h) (hy h)

abbrev Op := ↥(lattice k)

def atom (i : ℕ) : Op k := by
  refine ⟨fun n => if h : i < n+1 then coord k n ⟨i,h⟩ else ⊥,
    fun n m nm => ?_⟩
  dsimp only
  by_cases h : i < n+1
  · rw [dite_eq_left h,dite_eq_left (by omega)]
    exact fun x hx => (emb_chart (widen nm) ⟨i,h⟩ x).mpr hx
  · rw [dite_eq_right h]; exact bot_le

def spread : ℕ → Op k
  | 0 => atom k 0
  | i+1 => spread i ⊔ atom k (i+1)

lemma atom_le_spread {i} (h : i ≤ n) : atom k i ≤ spread k n := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ n ih =>
    rcases h.eq_or_lt with rfl | h
    · exact le_sup_right
    · exact (ih (by omega)).trans le_sup_left

lemma spread_top (n) : (spread k n).val n = ⊤ := by
  have cover : (⨆ i, coord k n i) = ⊤ := by
    change (⨆ i, relSnd (Index n) (Sp k) ⁻¹ᵁ chart i) = ⊤
    rw [← Scheme.Hom.preimage_iSup, iSup_chart]; rfl
  apply top_unique
  rw [← cover]
  refine iSup_le fun i => ?_
  have h := atom_le_spread k (Nat.le_of_lt_succ i.isLt)
  have h' := (show (atom k i.val).val ≤ _ from h) n
  simpa only [atom,dite_eq_left i.isLt] using h'

variable {k} in
def Small (U : Op k) : Prop := ∃ i, U ≤ atom k i

abbrev Pieces := {U : Op k // Small U}

@[implicit_reducible]
def incl : Pieces k ⥤ Op k where
  obj X := X.val
  map f := homOfLE (leOfHom f)

@[implicit_reducible]
def fibre (n : ℕ) : Op k ⥤ SmFT k where
  obj U := (stage k n).openSub (U.val n)
  map {U V} f := (stage k n).openIncl ((show U.val ≤ V.val from leOfHom f) n)
  map_id _ := SmFT.openIncl_self ..
  map_comp _ _ := (SmFT.openIncl_openIncl ..).symm

abbrev imm (n) (U : Op k) : (fibre k n).obj U ⟶ stage k n :=
  (stage k n).openImm _

lemma imm_comm (n) {U V : Op k} (f : U ⟶ V) :
    (fibre k n).map f ≫ imm k n V = imm k n U :=
  SmFT.openIncl_imm ..

lemma exists_tile (n) (X : Pieces k) :
    ∃ t : Tile (Index n) ((fibre k n).obj X.val).toSFT, t.pt = (imm k n X.val).base := by
  have : ∃ i, X.val.val n ≤ coord k n i := by
    obtain ⟨j,h⟩ := X.property
    have h' := (show X.val.val ≤ _ from h) n
    simp only [atom] at h'
    split at h'
    · exact ⟨_,h'⟩
    · exact ⟨0,h'.trans bot_le⟩
  obtain ⟨i,h⟩ := this
  exact chart_tile _ i (fun x _ => h x.property)

@[implicit_reducible]
def tiles (n) : Tiles k (Pieces k) (Index n) where
  sm := incl k ⋙ fibre k n
  tile X := (exists_tile k n X).choose
  naturality {X Y} f := by
    rw [(exists_tile k n X).choose_spec,(exists_tile k n Y).choose_spec]
    exact congrArg SmFT.Hom.base (imm_comm k n ((incl k).map f))

lemma tile_pt (n) (X : Pieces k) :
    ((tiles k n).tile X).pt = (imm k n X.val).base :=
  (exists_tile k n X).choose_spec

def step (h : n ≤ m) (U : Op k) : (fibre k n).obj U ⟶ (fibre k m).obj U :=
  (inc k h).openSub _ _ (U.property h)

lemma step_imm (h : n ≤ m) (U : Op k) :
    step k h U ≫ imm k m U = imm k n U ≫ inc k h :=
  SmFT.Hom.openSub_imm ..

instance (n) (U : Op k) : Mono (imm k n U) :=
  inferInstanceAs (Mono ((stage k n).openImm (U.val n)))

def stepNat (h : n ≤ m) : fibre k n ⟶ fibre k m where
  app := step k h
  naturality U V f := by
    rw [← cancel_mono (imm k m V),Category.assoc,step_imm,
      Category.assoc,imm_comm,step_imm,← Category.assoc,imm_comm]

def change (h : n ≤ m) : (tiles k n).sm ⟶ (tiles k m).sm :=
  Functor.whiskerLeft (incl k) (stepNat k h)

lemma fits (h : n ≤ m) (X : Pieces k) :
    ((change k h).app X).base ≫ ((tiles k m).tile X).pt =
      ((tiles k n).tile X).pt ≫ relEmb _ (widen h) := by
  rw [tile_pt,tile_pt]
  exact congrArg SmFT.Hom.base (step_imm k h X.val)

structure Stair where
  A : ℕ → Cell (Pieces k)
  extend {n m : ℕ} : n ≤ m → ∃ f : A n ⟶ A m, Clear0 f
  aug (n : ℕ) : (A n).map (incl k) ⟶ single (spread k n)
  clear (n : ℕ) : Clear0 (aug n)
  iso (n : ℕ) : IsIso ((Q k).map (evalArrow (fibre k n) (aug n)))

namespace Stair
variable {k} (S : Stair k) (n : ℕ)

abbrev L := (tiles k n).L (S.A n)

def bridge : under (S.L n) ≅ ((S.A n).map (incl k)).map (fibre k n) :=
  ((S.A n).mapCompIso (tiles k n).line (BMat.forget k _)).symm ≪≫
    (S.A n).mapCompIso (incl k) (fibre k n)

lemma bridge_entry (i) : Entry (S.bridge n).hom i i (𝟙 ((tiles k n).sm.obj ((S.A n).X i))) :=
  ((Entry.compIsoInv (S.A n) (tiles k n).line (BMat.forget k _) i).comp
    (Entry.compIso (S.A n) (incl k) (fibre k n) i)).cong (Category.id_comp _)

def toP : under (S.L n) ⟶ smP k (Index n) :=
  (S.bridge n).hom ≫ evalArrow (fibre k n) (S.aug n) ≫ singleMap (imm k n (spread k n))

lemma toP_entry (i) (hi : (S.A n).deg i = 0) :
    Entry (S.toP n) i () (imm k n ((S.A n).X i).val) := by
  obtain ⟨⟨⟩,_,f,hf⟩ := S.clear n i hi
  refine ((S.bridge_entry n i).comp ((evalArrow_entry (fibre k n) hf).comp
    (Entry.singleMap (imm k n (spread k n))))).cong ?_
  erw [Category.id_comp]
  exact imm_comm _ _ f

lemma toP_iso : IsIso ((Q k).map (S.toP n)) := by
  have : IsIso (imm k n (spread k n)) := by
    change IsIso ((stage k n).openImm ((spread k n).val n))
    rw [spread_top]
    infer_instance
  have : IsIso (singleMap (imm k n (spread k n))) :=
    inferInstanceAs (IsIso ((singleFunctor _).map _))
  have := S.iso n
  unfold toP
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance

def test : unsm (under (S.L n)) ⟶ PS k (Index n) :=
  evalArrow (SmFT.forget k) (S.toP n)

lemma covers : (tiles k n).Covers (S.test n) := by
  intro i hi
  rw [tile_pt]
  exact evalArrow_entry (SmFT.forget k) (S.toP_entry n i hi)

variable {s : k →+* ℂ}

lemma bijective (r : Realizes s) (i) : Function.Bijective (res s i (S.test n)) := by
  let u := mapSingleIso (SmFT.forget k) (stage k n)
  have e : (res s i (S.test n) : _ → _) =
      res s i (unsmMap (S.toP n)) ∘ res s i u.hom :=
    funext (res_comp _ _ _)
  rw [e]
  exact (r _ (S.toP_iso n) i).comp (res_iso ..)

theorem formula [KunB] (r : Realizes s) (p : HP s)
    {ι : Type} [Fintype ι] [DecidableEq ι] (pos : 0 < Fintype.card ι)
    (t : Finset ι) (d : ℕ) (hn : 0 < d) :
    p.LineFormula pos t d (S.test n) := by
  let m := n + (d + (Fintype.card ι - 1))
  have h : n ≤ m := Nat.le_add_right ..
  obtain ⟨f,hf⟩ := S.extend h
  obtain ⟨g,hg⟩ := (tiles k n).enlarge (tiles k m) (widen h)
    (change k h) (fits k h) (S.covers n) (S.covers m) hf
  exact p.lineFormula_of_larger pos t d _ _ _ g hg
    ((tiles k m).formula_big (S.covers m) t (S.bijective m r) p pos d hn
      (by rw [Index,Nat.card_fin]; unfold m; omega))

end Stair
end PTower
end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
