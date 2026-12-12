module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEt
public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath

/-!
# Transport of cell cohomology

Once the relative étale sheaf is a finite local system, we have
linear transport along étale paths. For convenience we state this
using variable models ("legs") for the fibers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open CategoryTheory AlgebraicGeometry Site

attribute [local irreducible] Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

universe u v

variable {S T : Scheme.{0}}

/-- A model for a fiber. -/
structure Leg (A : Cell (SFT S)) (x : S.GeomPt) where
  cell : Cell (SFT (Sp x.Ω))
  arrow : Along cell A x.hom
  cart : arrow.IsCart

/-- Hypotheses required for transport of cohomology. -/
structure EtReady (A : Cell (SFT S)) (R : Type u) [Ring R] [EtCellPBC.{u}]
    (i : ℤ) : Prop extends A.EtProper R where
  lisse : (toEtProper.sheets i).Lisse

variable {A : Cell (SFT S)} {B : Cell (SFT T)} {x y z : S.GeomPt}
  {u : T ⟶ S} {f : Along B A u}

namespace Leg

variable (l : A.Leg x) (R : Type u) [Ring R] (i : ℤ)

/-- Identification with the stalk. -/
abbrev stalk : l.cell.Het R i ≃ₗ[R] A.relHet R i x :=
  l.cart.stalkHet R i

theorem postEX_stalk {R' : Type v} [Ring R'] (α : R →+ R') (a) :
    (A.bch x.hom).postEX (SFT.forget _) i α (l.stalk R i a) =
      l.stalk R' i (l.cell.postEX (SFT.forget _) i α a) :=
  Along.postEX_pullHet R i α _ a

theorem stalk_pull (hf : f.IsCart) (t : x.Lift u)
    (k : Along l.cell B t.hom) (hk : k.base ≫ f.base = l.arrow.base) (b) :
    l.stalk R i (k.pullHet R i b) = hf.germHet R i t b :=
  l.cart.stalkHet_pull R i hf t k hk b

end Leg

theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.pushPath_embedding
    (s : x.Lift u) (t : y.Lift u)
    (e : EtEmbedding x y) (k : EtEmbedding s.up t.up) (he : k.hom = e.hom) :
    s.pushPath t k.path = e.path := by
  induction x, s using OverPoint.Lift.induction with | taut _ =>
  induction y, t using OverPoint.Lift.induction with | taut _ =>
  rw [OverPoint.Lift.pushPath_taut, EtEmbedding.sendPath_path]
  exact congrArg EtEmbedding.path (EtEmbedding.ext he)

namespace EtReady

variable {R : Type u} [Ring R] [EtCellPBC.{u}] {i : ℤ}
variable (h : A.EtReady R i) (l : A.Leg x) (m : A.Leg y) (n : A.Leg z)

include h

theorem finite : Finite (l.cell.Het R i) :=
  letI := h.lisse.finite x
  Finite.of_equiv _ (l.stalk R i).symm.toEquiv

def stalkTr (g : EtPath x y) : A.relHet R i x ≃ₗ[R] A.relHet R i y :=
  { g.trAdd h.lisse with
    map_smul' := fun c => g.tr_map h.lisse h.lisse (h.map_smul i c) }

/-- Transport of cell cohomology along étale paths. -/
def trHet (g : EtPath x y) : l.cell.Het R i ≃ₗ[R] m.cell.Het R i :=
  (l.stalk R i).trans ((h.stalkTr g).trans (m.stalk R i).symm)

theorem tr_stalk (g : EtPath x y) (a) :
    g.tr h.lisse (l.stalk R i a) = m.stalk R i (h.trHet l m g a) :=
  ((m.stalk R i).apply_symm_apply _).symm

theorem locallyConstant_trHet : IsLocallyConstant (h.trHet l m) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(FPath.locallyConstant_tr h.lisse).eventually_eq g] with k e
  ext a
  apply (m.stalk R i).injective
  rw [← tr_stalk, ← tr_stalk, e]

@[simp] theorem trHet_refl : h.trHet l l (.refl _) = .refl _ _ := by
  ext a
  apply (l.stalk R i).injective
  rw [← tr_stalk]
  simp

theorem trHet_trans (g : EtPath x y) (k : EtPath y z) :
    h.trHet l n (g.trans k) = (h.trHet l m g).trans (h.trHet m n k) := by
  ext a
  apply (n.stalk R i).injective
  simp [← tr_stalk]

theorem trHet_trans_apply (g : EtPath x y) (k : EtPath y z) (a) :
    h.trHet l n (g.trans k) a = h.trHet m n k (h.trHet l m g a) := by
  rw [h.trHet_trans l m]; rfl

@[simp] theorem trHet_symm (g : EtPath x y) :
    h.trHet m l g.symm = (h.trHet l m g).symm := by
  ext a
  apply (h.trHet l m g).injective
  rw [← trHet_trans_apply]
  simp

theorem postEX_trHet {R' : Type v} [Ring R'] [EtCellPBC.{v}]
    (h' : A.EtReady R' i) (g : EtPath x y) (α : R →+ R') (a) :
    m.cell.postEX (SFT.forget _) i α (h.trHet l m g a) =
      h'.trHet l m g (l.cell.postEX (SFT.forget _) i α a) := by
  apply (m.stalk R' i).injective
  rw [← m.postEX_stalk, ← h.tr_stalk, ← h'.tr_stalk, ← l.postEX_stalk]
  exact (g.tr_map h.lisse h'.lisse (h.map_postEX h'.toEtProper i α) _).symm

/-- Sections coming from total cohomology are transported along lifted paths. -/
theorem trHet_pushPath (hf : f.IsCart)
    (s : x.Lift u) (t : y.Lift u) (p : EtPath s.up t.up)
    (j : Along l.cell B s.hom) (hj : j.base ≫ f.base = l.arrow.base)
    (k : Along m.cell B t.hom) (hk : k.base ≫ f.base = m.arrow.base)
    (b : B.Het R i) :
    h.trHet l m (s.pushPath t p) (j.pullHet R i b) =
      k.pullHet R i b := by
  apply (m.stalk R i).injective
  rw [← tr_stalk, l.stalk_pull R i hf s j hj, m.stalk_pull R i hf t k hk]
  exact OverPoint.Lift.tr_pushPath h.lisse (fun _ v => hf.germHet R i v b)
    (hf.global_germHet h.toEtProper b) s t p

/-- Transport along a field embedding is the usual pullback. -/
theorem trHet_embedding (e : EtEmbedding x y)
    (k : Along m.cell l.cell (Sp.map e.hom))
    (hk : k.base ≫ l.arrow.base = m.arrow.base) (a) :
    h.trHet l m e.path a = k.pullHet R i a := by
  let s : x.Lift x.hom := ⟨𝟙 _, Category.id_comp _⟩
  let t : y.Lift x.hom := ⟨Sp.map e.hom, e.comm⟩
  let d : EtEmbedding s.up t.up := ⟨e.hom, Category.comp_id _⟩
  rw [← s.pushPath_embedding t e d rfl]
  simpa using h.trHet_pushPath l m l.cart s t d.path (.id _)
    (by simp) k hk a

/-- Functoriality of transport. -/
theorem trHet_along (h' : B.EtReady R i)
    (s : x.Lift u) (t : y.Lift u) (p : EtPath s.up t.up)
    (l' : B.Leg s.up) (m' : B.Leg t.up)
    (f : Along B A u)
    (j : Along l'.cell l.cell (𝟙 _)) (hj : j.base ≫ l.arrow.base = l'.arrow.base ≫ f.base)
    (k : Along m'.cell m.cell (𝟙 _)) (hk : k.base ≫ m.arrow.base = m'.arrow.base ≫ f.base)
    (a) :
    h'.trHet l' m' p (j.pullHet R i a) =
      k.pullHet R i (h.trHet l m (s.pushPath t p) a) := by
  induction x, s using OverPoint.Lift.induction with | taut z =>
  induction y, t using OverPoint.Lift.induction with | taut w =>
  apply (m'.stalk R i).injective
  rw [← tr_stalk]
  change p.tr _ (l'.cart.stalkHet _ _ _) = m'.cart.stalkHet _ _ _
  rw [← f.fiberHet_stalk R i z l.cart l'.cart j hj,
    ← f.fiberHet_stalk R i w m.cart m'.cart k hk]
  change _ = f.fiberHet _ _ _ (m.stalk R i _)
  rw [← tr_stalk, OverPoint.Lift.pushPath_taut, Geom.sendPath_tr]
  exact p.tr_map _ h'.lisse (h.map h'.toEtProper i f) _

/-- If extending the family allows trivializing a loop. -/
theorem trHet_eq_of_extend (hf : f.IsCart) (h' : B.EtReady R i)
    {y : T.GeomPt} (m : B.Leg y) (g : EtPath y y)
    (hg : (EtSite.map u).sendPath g = .refl _) (a) :
    h'.trHet m m g a = a := by
  apply (m.stalk R i).injective
  rw [← tr_stalk]
  obtain ⟨b, hb⟩ := (hf.bijective_fiberHet R i y).surjective (m.stalk R i a)
  rw [← hb]
  have t := g.tr_map (h.lisse.pull (EtSite.map u)) h'.lisse
    (h.map h'.toEtProper i f) b
  rwa [← Geom.sendPath_tr (ha := h.lisse), hg, FPath.tr_refl, Equiv.refl_apply] at t

end EtReady

open Deep

variable [EtCellPBC.{0}] {p : ℕ} [Fact p.Prime] {i : ℤ}

structure AdicReady (A : Cell (SFT S)) (p : ℕ) [Fact p.Prime] (i : ℤ) : Prop where
  ready (n : ℕ) : A.EtReady (ZMod (p^n)) i

namespace AdicReady

variable (h : A.AdicReady p i) (l : A.Leg x) (m : A.Leg y) (n : A.Leg z)

def trTower (g : EtPath x y) : (l.cell.etTower p i).Hom (m.cell.etTower p i) where
  f j := ((h.ready j).trHet l m g).toLinearMap.toAddMonoidHom
  comm {j r} d := (h.ready r).postEX_trHet l m (h.ready j) g ((ATower.base p).map d)

@[simp] theorem trTower_f (g : EtPath x y) (j) :
    (h.trTower l m g).f j =
      ((h.ready j).trHet l m g).toLinearMap.toAddMonoidHom := rfl

theorem bijective (g : EtPath x y) (j) :
    Function.Bijective ((h.trTower l m g).f j) :=
  ((h.ready j).trHet l m g).bijective

@[simp] theorem trTower_refl : h.trTower l l (.refl _) = .id _ := by ext; simp

theorem trTower_trans (g : EtPath x y) (k : EtPath y z) :
    h.trTower l n (g.trans k) = (h.trTower m n k).comp (h.trTower l m g) :=
  ATower.Hom.ext fun j => (h.ready j).trHet_trans_apply l m n g k

theorem trTower_embedding (e : EtEmbedding x y)
    (k : Along m.cell l.cell (Sp.map e.hom))
    (hk : k.base ≫ l.arrow.base = m.arrow.base) :
    h.trTower l m e.path = k.pullEtTower p i :=
  ATower.Hom.ext fun j => (h.ready j).trHet_embedding l m e k hk

def trETZ (g : EtPath x y) : l.cell.ETZ p i ≃ₗ[ℤ_[p]] m.cell.ETZ p i :=
  .ofBijective (h.trTower l m g).lim ((h.trTower l m g).lim_bijective (h.bijective l m g))

@[simp] theorem trETZ_apply (g : EtPath x y) (a j) :
    h.trETZ l m g a j = (h.ready j).trHet l m g (a j) := rfl

def trET (g : EtPath x y) : l.cell.ET p i ≃ₗ[ℚ_[p]] m.cell.ET p i :=
  .ofBijective (h.trTower l m g).rat ((h.trTower l m g).rat_bijective (h.bijective l m g))

theorem trET_toRat (g : EtPath x y) (a) :
    h.trET l m g ((l.cell.etTower p i).toRat a) =
      (m.cell.etTower p i).toRat (h.trETZ l m g a) :=
  (h.trTower l m g).rat_toRat a

theorem trETZ_eq (g : EtPath x y) (a) : h.trETZ l m g a = (h.trTower l m g).lim a := rfl

@[simp] theorem trETZ_refl : h.trETZ l l (.refl _) = .refl _ _ := by
  ext a : 1; simp [trETZ_eq]

theorem trETZ_trans (g : EtPath x y) (k : EtPath y z) (a) :
    h.trETZ l n (g.trans k) a = h.trETZ m n k (h.trETZ l m g a) := by
  simp [trETZ_eq, h.trTower_trans l m n g k]

@[simp] theorem trETZ_symm (g : EtPath x y) :
    h.trETZ m l g.symm = (h.trETZ l m g).symm := by
  ext a : 1
  apply (h.trETZ l m g).injective
  rw [← trETZ_trans]
  simp

theorem trETZ_embedding (e : EtEmbedding x y)
    (k : Along m.cell l.cell (Sp.map e.hom))
    (hk : k.base ≫ l.arrow.base = m.arrow.base) (a) :
    h.trETZ l m e.path a = k.pullETZ p i a := by
  rw [trETZ_eq, h.trTower_embedding l m e k hk]

theorem trET_eq (g : EtPath x y) (a) : h.trET l m g a = (h.trTower l m g).rat a := rfl

@[simp] theorem trET_refl : h.trET l l (.refl _) = .refl _ _ := by
  ext a : 1; simp [trET_eq]

theorem trET_trans (g : EtPath x y) (k : EtPath y z) (a) :
    h.trET l n (g.trans k) a = h.trET m n k (h.trET l m g a) := by
  simp [trET_eq, h.trTower_trans l m n g k]

@[simp] theorem trET_symm (g : EtPath x y) :
    h.trET m l g.symm = (h.trET l m g).symm := by
  ext a : 1
  apply (h.trET l m g).injective
  rw [← trET_trans]
  simp

theorem trET_embedding (e : EtEmbedding x y)
    (k : Along m.cell l.cell (Sp.map e.hom))
    (hk : k.base ≫ l.arrow.base = m.arrow.base) (a) :
    h.trET l m e.path a = k.pullET p i a := by
  rw [trET_eq, h.trTower_embedding l m e k hk]

include h

theorem trTower_eq_of_extend (hf : f.IsCart) (h' : B.AdicReady p i)
    {y : T.GeomPt} (m : B.Leg y) (g : EtPath y y)
    (hg : (EtSite.map u).sendPath g = .refl _) :
    h'.trTower m m g = .id _ :=
  ATower.Hom.ext fun j => (h.ready j).trHet_eq_of_extend hf (h'.ready j) m g hg

theorem trET_eq_of_extend (hf : f.IsCart) (h' : B.AdicReady p i)
    {y : T.GeomPt} (m : B.Leg y) (g : EtPath y y)
    (hg : (EtSite.map u).sendPath g = .refl _) :
    h'.trET m m g = .refl _ _ := by
  ext a : 1
  simp [trET_eq, h.trTower_eq_of_extend hf h' m g hg]

end AdicReady

structure FullReady (A : Cell (SFT S)) (i : ℤ) : Prop where
  ready (n : ℕ) [NeZero n] : A.EtReady (ZMod n) i

theorem FullReady.adic (h : A.FullReady i) (p : ℕ) [Fact p.Prime] :
    A.AdicReady p i :=
  ⟨fun _ => h.ready _⟩

end OAI.NumberTheory.Transcendence.Cell
