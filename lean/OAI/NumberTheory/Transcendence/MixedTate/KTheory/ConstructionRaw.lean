module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionPChain
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionFlags
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Rowwise

/-!
# Raw S construction

`raw`: the total complex of rational chains on the bisimplicial
space of exact flags and their isomorphisms. Functoriality including
the prism for natural isomorphisms, finiteness property, and suspension
from core chains. Comparison to diagonal chains. Doubling and extraction of weight
one to obtain an intermediate complex `W`.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Simplicial Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open SC Cx PCat

variable {C D E : PCat} {i j : ℤ}

@[implicit_reducible] def coreChains : PChain where
  obj C := bar (Core C)
  map f := barMap f.F.core
  map_id _ := barMap_id
  map_comp f g := barMap_comp f.F.core g.F.core
  rat C := inferInstanceAs ((bar (Core C)).Scalar ℚ)
  prism u := barPrism u.iso.core.hom
  pre u f _ x := barPrism_left f.F.core u.iso.core.hom x
  post u f _ x := barPrism_right u.iso.core.hom f.F.core x

section

variable {J L : Type} [SmallCategory J] [SmallCategory L]

local instance core_faithful (F : J ⥤ L) [F.Faithful] : F.core.Faithful where
  map_injective h := Core.hom_ext (F.map_injective (congrArg (fun f => f.iso.hom) h))

local instance core_full (F : J ⥤ L) [F.Full] [F.Faithful] : F.core.Full where
  map_surjective f := ⟨⟨F.preimageIso f.iso⟩, Core.hom_ext (F.map_preimage _)⟩

lemma core_finitary : coreChains.Finitary where
  inj {C D f} h i := by
    have := h.faithful
    refine injective_barMap _ ?_ _
    rintro ⟨x⟩ ⟨y⟩ e
    exact congrArg Core.mk (h.inj (congrArg Core.of e))
  cover {C I B f} h i x := by
    induction x using chain_induction with
    | zero => exact ⟨h.nonempty.some,0,map_zero _⟩
    | add _ _ e k => exact PChain.cover_add h e k
    | @single n hi x a =>
      change Fin (n+1) ⥤ Core C at x
      obtain ⟨j,hj⟩ := h.cover_finite (fun k => (x.obj k).of)
      have := (h.emb j).full
      have := (h.emb j).faithful
      have hcore (k) : x.obj k ∈ Set.range (f j).F.core.obj := by
        obtain ⟨y,hy⟩ := hj k
        exact ⟨⟨y⟩,congrArg Core.mk hy⟩
      obtain ⟨y,rfl⟩ := range_comp_functor _ _ hcore
      exact ⟨j,_, chainMap_single _ (nerveMap (f j).F.core) hi y a⟩

end

open Flags BackTower
open SimplexCategory (δ)
variable {n : ℕ}

namespace Raw

abbrev slice (a : SimplexCategory) (C : PCat) := coreChains.obj (cat a C)

@[implicit_reducible]
def seq (C : PCat) : SimplicialObject Cx where
  obj a := slice a.unop C
  map α := coreChains.map (res C α.unop)
  map_id _ := coreChains.map_id _
  map_comp α β := coreChains.map_comp (res C α.unop) (res C β.unop)

@[implicit_reducible] def faces (C : PCat) : BackSemi (fun n => slice ⦋n⦌ C) where
  face k := (seq C).δ k
  face_face h := (seq C).δ_comp_δ h

lemma face_eq (k : Fin (n+2)) :
    (faces C).face k = coreChains.map (res C (δ k)) := rfl

abbrev tower (C : PCat) := (faces C).tower
abbrev total (C : PCat) := (tower C).tot

instance : (tower C).IsLinear ℚ where
  linear _ := Cx.Hom.linear_rat _

@[implicit_reducible] def tmap (f : C ⟶ D) : (tower C).Hom (tower D) :=
  (faces C).hom (faces D) (fun n => coreChains.map (push ⦋n⦌ f))
    (fun k => (coreChains.map_comp (push _ f) (res D (δ k))).symm.trans
      (coreChains.map_comp (res C (δ k)) (push _ f)))

lemma tmap_app (f : C ⟶ D) (n) :
    (tmap f).app n = coreChains.map (push ⦋n⦌ f) := rfl

lemma tmap_id : tmap (𝟙 C) = .id _ :=
  Hom.ext fun _ => coreChains.map_id _

lemma tmap_comp (f : C ⟶ D) (g : D ⟶ E) :
    tmap (f ≫ g) = (tmap g).comp (tmap f) :=
  Hom.ext fun _ => coreChains.map_comp (push _ f) (push _ g)

def colPrism (u : Cell C D) : ColHomotopy (tmap u.tgt) (tmap u.src) :=
  (faces C).colHomotopy (faces D) (fun n => coreChains.prism (cell ⦋n⦌ u))
    (fun k _ x => (coreChains.pre _ (res C (δ k)) x).symm.trans
      (coreChains.post (cell _ u) (res D (δ k)) x))

lemma prism_entry (u : Cell C D) (h : j = bdeg i n) (x : (slice ⦋n⦌ C).E j) :
    (colPrism u).tot.s i ((tower C).entry n h x) =
      sign n • (tower D).entry n (by bomega) ((coreChains.prism (cell ⦋n⦌ u)).s _ x) := by
  subst j
  apply tot_ext
  intro p
  obtain rfl|ne := eq_or_ne p n
  · simp; rfl
  · simp [ne]

end Raw

open Raw

/-- Rational chains on the S construction, as total complex. -/
@[implicit_reducible]
def raw : PChain where
  obj := total
  map f := (tmap f).tot
  map_id _ := by rw [tmap_id]; exact Hom.tot_id
  map_comp _ _ := by rw [tmap_comp]; exact Hom.tot_comp ..
  rat C := inferInstanceAs ((total C).Scalar ℚ)
  prism u := (colPrism u).tot
  pre u f i x := by
    induction x using BackTower.induction with
    | zero => simp
    | add => simp only [map_add, *]
    | entry => rw [Hom.tot_entry, tmap_app, prism_entry, prism_entry, cell_pre, coreChains.pre]
  post u f i x := by
    induction x using BackTower.induction with
    | zero => simp
    | add => simp only [map_add, *]
    | entry =>
      rw [prism_entry, prism_entry, cell_post, coreChains.post, map_zsmul, Hom.tot_entry, tmap_app]

lemma raw_finitary : raw.Finitary where
  inj h i := Hom.injective_tot _ _ (fun _ => core_finitary.inj (embedding h) _)
  cover h i x := by
    induction x using BackTower.induction with
    | zero => exact ⟨h.nonempty.some, 0, map_zero _⟩
    | add _ _ p q => exact PChain.cover_add h p q
    | entry n x =>
      obtain ⟨j,x,rfl⟩ := core_finitary.cover (wide h) x
      exact ⟨j,_, (tmap _).tot_entry n rfl x⟩

namespace Raw

/-! ## Sigma -/

abbrev shifted := raw.shift (-1)

def put (n : ℕ) (h : j = i-1+n) : (slice ⦋n⦌ C).E j →+ (shifted.obj C).E i :=
  (shift.mk rfl).comp ((tower C).entry n h)

lemma put_reindex {k : ℤ} (h : j = i-1+n) (e : k = j) (x : (slice ⦋n⦌ C).E k) :
    put n h ((slice ⦋n⦌ C).reindex e x) = put n (e.trans h) x := by
  cases e; rfl

lemma put_map (f : C ⟶ D) (h : j = i-1+n) (x : (slice ⦋n⦌ C).E j) :
    (shifted.map f).f i (put n h x) =
      put n h ((coreChains.map (push _ f)).f j x) :=
  (tmap f).tot_entry n h x

lemma put_prism (u : Cell C D) (h : j = i-1+n) (x : (slice ⦋n⦌ C).E j) :
    (shifted.prism u).s i (put n h x) =
      -(sign n • put n (by omega) ((coreChains.prism (cell _ u)).s _ x)) := by
  rw [PChain.shift_prism]
  change sign (-1) • shift.mk _ ((colPrism u).tot.s _ ((tower C).entry n h x)) = _
  rw [prism_entry]
  apply shift.ext
  simp [put]

lemma d_put {k l : ℤ} (e : i+1=k) (e' : j+1=l) (h : j = i-1+(n+1:ℕ)) (x : (slice ⦋n+1⦌ C).E j) :
    (shifted.obj C).d e (put (n+1) h x) =
      sign n • put (n+1) (by omega) ((slice ⦋n+1⦌ C).d e' x) -
      put n (by omega) (((tower C).d n).f _ x) := by
  obtain rfl : l = bdeg (k + -1) (n+1) := by bomega
  apply shift.ext
  change shift.val ((((tower C).tot.shift (-1)).d e) _) = _
  simp [put]
  erw [d_entry_succ, neg_sub]

variable {z : C} {z' : D}

def ed (hz : IsZero z) : coreChains.obj C ⟶ slice ⦋1⦌ C :=
  coreChains.map (edgeHom hz)

lemma d_ed (hz : IsZero z) : ed hz ≫ (tower C).d 0 = 0 := by
  rw [BackSemi.d_zero, face_eq, face_eq, ed, Preadditive.comp_sub, ← coreChains.map_comp,
    ← coreChains.map_comp]
  exact sub_eq_zero.mpr (congrArg _ (PCat.hom_ext (edge_faces hz)))

def sigma (hz : IsZero z) : coreChains.obj C ⟶ shifted.obj C where
  f i := (put 1 (by omega)).comp ((ed hz).f i)
  comm e x := by
    rw [AddMonoidHom.comp_apply, d_put (n := 0) e e, Cx.Hom.comm]
    have d := Cx.Hom.congr_f (d_ed hz) x
    simp at d
    simp [d]

lemma sigma_f (hz : IsZero z) (x : (coreChains.obj C).E i) :
    (sigma hz).f i x = put 1 (by omega) ((ed hz).f i x) := rfl

lemma sigma_map (hz : IsZero z) (f : C ⟶ D)
    (hz' : IsZero z') (e : f.F.obj z = z') :
    sigma hz ≫ shifted.map f = coreChains.map f ≫ sigma hz' := by
  have h : ed hz ≫ coreChains.map (push ⦋1⦌ f) = coreChains.map f ≫ ed hz' := by
    rw [ed, ed, ← coreChains.map_comp, ← coreChains.map_comp]
    exact congrArg _ (PCat.hom_ext (edge_post hz f hz' e))
  apply Cx.Hom.ext
  intro i x
  simp only [comp_f, AddMonoidHom.comp_apply, sigma_f, put_map]
  exact congrArg _ (Cx.Hom.congr_f h x)

lemma sigma_prism (hz : IsZero z) (u : Cell C D)
    (hz' : IsZero z') (l : u.src.F.obj z = z') (r : u.tgt.F.obj z = z')
    (x : (coreChains.obj C).E i) :
    (shifted.prism u).s i ((sigma hz).f i x) =
      (sigma hz').f _ ((coreChains.prism u).s i x) := by
  rw [sigma_f, put_prism, ed, ← coreChains.pre, edge_cell hz u hz' l r, coreChains.post]
  simp [sigma_f, ed]

variable {I J : Type} [Groupoid.{0} I] [Groupoid.{0} J]

abbrev via (F : J ⥤ C) : bar J ⟶ coreChains.obj C :=
  barMap (Core.functorToCore F)

lemma via_pre (L : I ⥤ J) (F : J ⥤ C) :
    via (C := C) (L ⋙ F) = barMap L ≫ via F := by
  have : Core.functorToCore (L ⋙ F) = L ⋙ Core.functorToCore F :=
    Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (Core.hom_ext rfl))
  rw [via, this]
  exact barMap_comp ..

lemma via_post (F : J ⥤ C) (f : C ⟶ D) :
    via (F ⋙ f.F) = via F ≫ coreChains.map f :=
  barMap_comp (Core.functorToCore F) f.F.core

abbrev tri (hz : IsZero z) {F G H : J ⥤ C} {u : F ⟶ G} {v : G ⟶ H} (s : SES u v) :
    bar J ⟶ slice ⦋2⦌ C :=
  via (C := cat _ C) (triangles hz s)

section

variable (hz : IsZero z) {F G H : J ⥤ C} {u : F ⟶ G} {v : G ⟶ H} (s : SES u v)

lemma d_one :
    (tower C).d 1 = (faces C).face 0 - (faces C).face 1 + (faces C).face 2 := by
  simp [tower, BackSemi.d, Semi.alt_succ, sub_sub_eq_add_sub, add_sub_right_comm]

lemma tri_d :
    tri hz s ≫ (tower C).d 1 = via H ≫ ed hz - (via G ≫ ed hz) + (via F ≫ ed hz) := by
  rw [d_one, Preadditive.comp_add, Preadditive.comp_sub, ed, tri]
  rw [face_eq, face_eq, face_eq]
  simp only [← via_post]
  erw [triangles_δ₀, triangles_δ₁, triangles_δ₂]
  rfl

lemma tri_pre (L : I ⥤ J) :
    tri hz ((IsExactFn.before L).map s) = barMap L ≫ tri hz s := by
  rw [tri, tri, ← via_pre, triangles_pre]

lemma tri_post (f : C ⟶ D) (hz' : IsZero z') (e : f.F.obj z = z') :
    tri hz' (f.exact.after.map s) = tri hz s ≫ coreChains.map (push _ f) := by
  rw [tri, tri, ← via_post, triangles_post hz f hz' e]

def sigmaAdd (s : SES u v) :
    Homotopy (via G ≫ sigma hz) ((via F ≫ sigma hz) + (via H ≫ sigma hz)) where
  s i := (put 2 (by omega)).comp ((tri hz s).f i)
  s_d {i j} e x := by
    obtain rfl : i = j-1 := by omega
    simp only [AddMonoidHom.comp_apply]
    rw [d_put (n := 1) _ e, Cx.Hom.comm]
    have w := Cx.Hom.congr_f (tri_d hz s) x
    simp at w
    rw [w]
    simp [sigma_f]

    abel

lemma sigmaAdd_pre (L : I ⥤ J) (x : (bar I).E i) :
    (sigmaAdd hz ((IsExactFn.before L).map s)).s i x =
      (sigmaAdd hz s).s i ((barMap L).f i x) := by
  simp only [sigmaAdd, tri_pre hz s L]; rfl

lemma sigmaAdd_post (f : C ⟶ D) (hz' : IsZero z') (e : f.F.obj z = z') (x : (bar J).E i) :
    (sigmaAdd hz' (f.exact.after.map s)).s i x =
      (shifted.map f).f _ ((sigmaAdd hz s).s i x) := by
  simp only [sigmaAdd, AddMonoidHom.comp_apply, tri_post hz s f hz' e, put_map]; rfl

end

/-! ## Comparison with diagonal -/

variable {a b : SimplexCategory}

abbrev vertexFun (α : a ⟶ b) : V a ⥤ V b :=
  (SimplexCategory.toCat.map α).toFunctor

abbrev ChainsOfFlags (a b : SimplexCategory) (C : PCat) :=
  V b ⥤ Core (Flags a C)

@[implicit_reducible] def space (C : PCat) : Bi (Type) where
  obj ab := ChainsOfFlags ab.1.unop ab.2.unop C
  map f := ↾fun X => vertexFun f.2.unop ⋙ X ⋙ (res C f.1.unop).F.core
  map_id _ := rfl
  map_comp _ _ := rfl

def spaceMap (f : C ⟶ D) : space C ⟶ space D where
  app _ := ↾fun X => X ⋙ (push _ f).F.core
  naturality _ _ _ := rfl

lemma row_space (n : ℕ) :
    (space C).row n = nerve (Core (Flags ⦋n⦌ C)) := rfl

abbrev linearSpace (C) := Bi.linearize ℚ (space C)
abbrev linearMap (f : C ⟶ D) := Bi.linearizeMap ℚ (spaceMap f)

def baseSpace (C : PCat) : SimplicialObject SSet where
  obj a := nerve (Core (Flags a.unop C))
  map α := nerveMap (res C α.unop).F.core
  map_id _ := rfl
  map_comp _ _ := rfl

def idRow (C) (n) : (baseSpace C).obj (op ⦋n⦌) ⟶ (space C).row n := 𝟙 _

lemma idRow_face {n} (k : Fin (n+2)) :
    idRow C (n+1) ≫ (space C).rows.δ k = (baseSpace C).δ k ≫ idRow C n := rfl

lemma idRow_map (f : C ⟶ D) (n) :
    idRow C n ≫ Bi.rowMap (spaceMap f) n =
      nerveMap (push ⦋n⦌ f).F.core ≫ idRow D n := rfl

def bridge (C : PCat) : (tower C).Hom (linearSpace C).tower :=
  (faces C).hom (linearSpace C).faces (fun n => chainMap ℚ (idRow C n)) fun k =>
    ((chainMap_comp _ _ ((space C).rows.δ k)).symm.trans
      (congrArg (chainMap ℚ) (idRow_face k))).trans (chainMap_comp ..)

lemma bridge_square (f : C ⟶ D) :
    (Bi.towerMap (linearMap f)).comp (bridge C) = (bridge D).comp (tmap f) :=
  Hom.ext fun n =>
    ((chainMap_comp _ _ _).symm.trans
      (congrArg (chainMap ℚ) (idRow_map f n))).trans (chainMap_comp ..)

lemma bridge_qiso : (bridge C).tot.Qiso :=
  (bridge C).qiso_tot fun n => qiso_chainMap ℚ (idRow C n) (fun _ => Function.bijective_id)

@[implicit_reducible] def diag (C : PCat) : SSet := (space C).diag

def diagMap (f : C ⟶ D) : diag C ⟶ diag D := Bi.diagMap (spaceMap f)

lemma diag_id : diagMap (𝟙 C) = 𝟙 _ := rfl
lemma diag_comp (f : C ⟶ D) (g : D ⟶ E) : diagMap (f ≫ g) = diagMap f ≫ diagMap g := rfl

def compare (C : PCat) : raw.obj C ⟶ chains (diag C) :=
  (linearSpace C).ez.comp (bridge C).tot

lemma compare_qiso : (compare C).Qiso :=
  (linearSpace C).ez_qiso.comp bridge_qiso

lemma compare_natural (f : C ⟶ D) :
    raw.map f ≫ compare D = compare C ≫ chainMap ℚ (diagMap f) := by
  change (((linearSpace D).ez).comp _).comp (tmap f).tot =
    (Bi.dmap (linearMap f)).comp (((linearSpace C).ez).comp _)
  rw [Cx.Hom.comp_assoc, ← Hom.tot_comp, ← bridge_square, Hom.tot_comp, ← Cx.Hom.comp_assoc]
  rw [← Cx.Hom.comp_assoc, ← Bi.ez_natural]

lemma compare_H (f : C ⟶ D) (x : (raw.obj C).H i) :
    rhMap (diagMap f) ((compare C).H i x) = (compare D).H i ((raw.map f).H i x) := by
  simpa using Cx.Hom.congr_H (compare_natural f).symm x

lemma H_iff (f g : C ⟶ D) (i : ℤ) :
    (raw.map f).H i = (raw.map g).H i ↔
      (rhMap (diagMap f) : rh (diag C) i →+ _) = rhMap (diagMap g) := by
  constructor
  · intro h; ext x
    obtain ⟨x,rfl⟩ := (compare_qiso i).2 x
    rw [compare_H, compare_H, h]
  · intro h; ext x
    exact (compare_qiso i).1 (by rw [← compare_H, ← compare_H, h])

lemma diag_iso {f g : C ⟶ D} (u : f.F ≅ g.F) (x : rh (diag C) i) :
    rhMap (diagMap f) x = rhMap (diagMap g) x :=
  DFunLike.congr_fun ((H_iff ..).mp (raw.H_iso u i)) x

end Raw
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.PCat
open Construction

variable {C D E : PCat}

def nullFn (C : PCat) {z : D} (hz : IsZero z) : C ⟶ D where
  F := (Functor.const C).obj z
  exact :=
    { add := ⟨hz.eq_of_src _ _⟩
      map := fun _ => SES.of_zero_right hz (𝟙 z) _ }

variable [HasBinaryBiproducts D]

def plus (f g : C ⟶ D) : C ⟶ D :=
  ⟨stdSum f.F g.F, f.exact.sum g.exact (stdSumData _ _)⟩

def plusData (f g : C ⟶ D) : BiprodData f.F g.F (plus f g).F :=
  stdSumData _ _

lemma comp_plus (e : E ⟶ C) (f g : C ⟶ D) :
    e ≫ plus f g = plus (e ≫ f) (e ≫ g) := rfl

def plusComp [HasBinaryBiproducts E] (f g : C ⟶ D) (e : D ⟶ E) :
    (plus f g ≫ e).F ≅ (plus (f ≫ e) (g ≫ e)).F :=
  ((plusData f g).push ((Functor.whiskeringRight _ _ _).obj e.F)).iso (plusData (f ≫ e) (g ≫ e))

def leftUnit (f : C ⟶ D) {z : D} (hz : IsZero z) :
    (plus (nullFn _ hz) f).F ≅ f.F :=
  (plusData ..).iso (BiprodData.ofIsZero _ (Flags.dz hz)).swap

def rightUnit (f : C ⟶ D) {z : D} (hz : IsZero z) :
    (plus f (nullFn _ hz)).F ≅ f.F :=
  (plusData ..).iso (BiprodData.ofIsZero _ (Flags.dz hz))

lemma dbl_eq : PChain.double D = plus (𝟙 D) (𝟙 D) := rfl

def doubleComp [HasBinaryBiproducts E] (e : D ⟶ E) :
    (PChain.double D ≫ e).F ≅ (e ≫ PChain.double E).F :=
  plusComp (𝟙 D) (𝟙 D) e

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.PCat

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open PCat Cx SC

/-- Combine cores in a strictly natural way. -/
def packCore (J L : Type) [SmallCategory J] [SmallCategory L] :
    Core J × Core L ⥤ Core (J × L) where
  obj x := ⟨(x.1.of, x.2.of)⟩
  map f := ⟨Iso.prod f.1.iso f.2.iso⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Raw
open MonoidalCategory CartesianMonoidalCategory

variable {C D E : PCat} {i : ℤ}

def diagPack : diag C ⊗ diag D ⟶ diag (pairCat C D) where
  app _ := ↾fun x => Functor.prod' x.1 x.2 ⋙ packCore _ _ ⋙ Flags.pack.F.core
  naturality _ _ _ := rfl

lemma pack_fst : diagPack ≫ diagMap (πL C D) = fst _ _ := rfl

lemma pack_snd : diagPack ≫ diagMap (πR C D) = snd _ _ := rfl

lemma pack_lift (f : E ⟶ C) (g : E ⟶ D) :
    CartesianMonoidalCategory.lift (diagMap f) (diagMap g) ≫ diagPack =
      diagMap (PCat.pair f g) := rfl

lemma pack_tensor (f : C ⟶ E) (g : D ⟶ E) (k : pairCat E E ⟶ E) :
    (diagMap f ⊗ₘ diagMap g) ≫ diagPack ≫ diagMap k =
      diagPack ≫ diagMap (PCat.pair (πL _ _ ≫ f) (πR _ _ ≫ g) ≫ k) := rfl

/-- The vertex corresponding to a zero object. -/
def pt {z : C} (hz : IsZero z) : (diag C) _⦋0⦌ :=
  (Functor.const (V ⦋0⦌)).obj (Core.mk (⟨(Functor.const _).obj z,
    IsFlag.of_zero (fun _ => hz)⟩ : Flags ⦋0⦌ C))

lemma diag_null {z : C} (hz : IsZero z) :
    diagMap (nullFn D hz) = SSet.const (pt hz) := rfl

lemma is_pt (x : (diag C) _⦋0⦌) : ∃ z, ∃ hz : IsZero z, x = pt hz := by
  change V ⦋0⦌ ⥤ Core (Flags ⦋0⦌ C) at x
  let hz := (x.obj 0).of.isFlag.diag_zero 0
  refine ⟨_, hz, ?_⟩
  refine CategoryTheory.Functor.ext (fun j => ?_) ?_
  · fin_cases j
    exact congrArg Core.mk (Flags.ext0 rfl)
  · intro j k f
    exact Core.hom_ext ((Flags.zero _).eq_of_src ..)

variable [HasBinaryBiproducts C]

def μ (C : PCat) [HasBinaryBiproducts C] : diag C ⊗ diag C ⟶ diag C :=
  diagPack ≫ diagMap (plus (πL C C) (πR C C))

local notation "sqPair" => CartesianMonoidalCategory.lift

lemma μ_lift (f g : D ⟶ C) :
    sqPair (diagMap f) (diagMap g) ≫ μ C = diagMap (plus f g) := by
  rw [μ, ← Category.assoc, pack_lift, ← diag_comp]; rfl

lemma dbl_μ : dbl (μ C) = diagMap (PChain.double C) :=
  μ_lift (𝟙 C) (𝟙 C)

variable [HasZeroObject C]

lemma doubling :
    Doubling (V := rh (diag C)) (μ C) (fun _ => .id _) (fun _ => rhMap (diagMap (PChain.double C))) where
  inhabited := ⟨pt (isZero_zero C)⟩
  surj _ := Function.surjective_id
  dbl_q _ := by rw [dbl_μ]; rfl
  comm z := by
    rw [dbl_μ, μ, Category.assoc, pack_tensor, ← diag_comp, rhMap_comp, rhMap_comp diagPack]
    exact diag_iso (plusComp (πL _ _) (πR _ _) (PChain.double C)) _
  left x y := by
    obtain ⟨z,hz,rfl⟩ := is_pt x
    rw [rhProd_apply, rhCross_point_left, ← rhMap_comp, ← diag_null, ← diag_id, μ_lift]
    exact (diag_iso (leftUnit _ hz) y).trans (rhMap_id y)
  right x y := by
    obtain ⟨z,hz,rfl⟩ := is_pt y
    rw [rhProd_apply, rhCross_point_right, ← rhMap_comp, ← diag_null, ← diag_id, μ_lift]
    exact (diag_iso (rightUnit _ hz) x).trans (rhMap_id x)
  mul h := ⟨rhProd (μ C) h, fun _ _ => rfl⟩

lemma weights (x : (raw.obj C).H i) :
    InWeights ((raw.map (PChain.double C)).H i) Set.univ x :=
  .of_injective _ (compare_H (PChain.double C)) (compare_qiso i).1 (doubling.all _)

lemma mixed (f g : D ⟶ C) (x : (raw.obj D).H i) :
    InWeights ((raw.map (PChain.double C)).H i) {n | n ≠ 1}
      ((raw.map (plus f g)).H i x - ((raw.map f).H i x + (raw.map g).H i x)) := by
  refine .of_injective _ (compare_H (PChain.double C)) (compare_qiso i).1 ?_
  rw [map_sub, map_add, ← compare_H, ← compare_H, ← compare_H]
  generalize ((compare D).H i x) = y
  obtain h|rfl|h := lt_trichotomy i 0
  · have := (doubling (C := C)).mixed h (rhMap (sqPair (diagMap f) (diagMap g)) y)
    simp only [← rhMap_comp, μ_lift, lift_fst, lift_snd] at this
    exact this.mono (fun n hn => show n ≠ 1 from ((show 2 ≤ n from hn).trans_lt' (by decide)).ne')
  · exact .eigen (by decide : (0:ℕ) ≠ 1) (by rw [pow_zero, one_smul]; exact doubling.zero _)
  · rw [(rh_pos h).allEq y 0, map_zero, map_zero, map_zero, add_zero, sub_self]
    exact .zero

end Raw

/-- Intermediate stage before shifting and adjoining the formal zero.
We hide this stage to keep later definitional equalities inexpensive. -/
opaque interimChoice : {W : PChain // W = raw.select.reduce} := ⟨_, rfl⟩

@[implicit_reducible] def W := interimChoice.val

lemma W_eq : W = raw.select.reduce := interimChoice.property

lemma W_pointed : W.Pointed := by rw [W_eq]; exact PChain.pointed_reduce _

open PChain

opaque interimProj :
    {p : Map raw.select W // ∀ C, (p.app C).Qiso} := by
  rw [W_eq]
  exact ⟨_, fun _ => select_reduction_qiso raw raw_finitary⟩

def WProj : Map raw W := raw.η.trans interimProj.val

variable {C D : PCat} {i : ℤ}

lemma W_selects [HasBinaryBiproducts C] [HasZeroObject C] :
    Selects ((raw.map (double C)).H i) ((WProj.app C).H i) := by
  change Selects _ ((raw.η.app C ≫ interimProj.val.app C).H i)
  rw [comp_H]
  exact (raw.selects Raw.weights).post _ (interimProj.property C i)

lemma W_plus [HasBinaryBiproducts C] [HasZeroObject C] [HasBinaryBiproducts D] [HasZeroObject D]
    (f g : C ⟶ D) (i : ℤ) :
    (W.map (plus f g)).H i = (W.map f).H i + (W.map g).H i := by
  ext x
  obtain ⟨x,rfl⟩ := W_selects.surj x
  simp only [AddMonoidHom.add_apply, WProj.natural_H]
  rw [← map_add, ← sub_eq_zero, ← map_sub, W_selects.kernel]
  exact Raw.mixed f g x

lemma W_eq_of_raw [HasBinaryBiproducts C] [HasZeroObject C] {f g : C ⟶ D}
    (h : (raw.map f).H i = (raw.map g).H i) :
    (W.map f).H i = (W.map g).H i := by
  ext x
  obtain ⟨x,rfl⟩ := W_selects.surj x
  rw [WProj.natural_H, WProj.natural_H, h]

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
