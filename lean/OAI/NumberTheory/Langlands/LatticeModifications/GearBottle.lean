module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasGear
public import OAI.NumberTheory.Langlands.MatricesDab
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetImprint
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Across
public import OAI.NumberTheory.Langlands.AG.EQC.Tensor

import OAI.NumberTheory.Langlands.LatticeModifications.AtlasStandard
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# The equivariant bottle

Finite precision equivariance of the residue pages and ink maps on a gear,
for use in wall identities. The formula uses ordinary ghost gauges
representing the arrow at a perfect test.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (σ : E ≃ E)
  (A u v B : List (Step n E)) (x y : Step n E) (l : ℕ∞)

instance : PerfectLocal p (gear p k A u v B) := by unfold gear; infer_instance

namespace uGear
open uAtlas

instance : PerfectLocal p (uGear p k σ A u v B l) := by unfold uGear; infer_instance

variable {A u v B x y l} {m : ℕ∞}

instance (h : Room (A ++ (u ++ B)) l m) (h' : Room (A ++ (v ++ B)) l m) :
    PerfectLocal p (action p k σ h h').gd.arr := by
  change PerfectLocal _ (pb (isoJet.src p k n E m) (base ..))
  infer_instance

variable (A B x y l)

def bottleSeat (t i : Bool) :
    uGear p k σ A [x,y] [y,x] B l ⟶ latSpace p k n E :=
  core .. ≫ pair.side p k x y t ≫ chain.slot p k y i

omit [Finite E] in
lemma seat_old (i : Bool) :
    ∃ j, bottleSeat p k σ A B x y l false i =
      fst .. ≫ returnLeg.path .. ≫ chain.vertex _ _ _ j := by
  simp only [bottleSeat, core, pair.side, Bool.false_eq_true, ↓reduceIte, Category.assoc,
    gear.condition_assoc, fst_path_assoc]
  cases i
  · exact ⟨A.length + 2,rfl⟩
  · exact ⟨A.length + 1,rfl⟩

omit [Finite E] in
lemma seat_new (i : Bool) :
    ∃ j, bottleSeat p k σ A B x y l true i =
      snd .. ≫ returnLeg.path .. ≫ chain.vertex _ _ _ j := by
  simp only [bottleSeat, core, pair.side, ↓reduceIte, Category.assoc, ← gear.snd_mid_assoc,
    snd_path_assoc]
  cases i
  · exact ⟨A.length + 1,rfl⟩
  · exact ⟨A.length,rfl⟩

variable {A B x y l}
  (h : Room (A ++ ([x,y] ++ B)) l m)
  (h' : Room (A ++ ([y,x] ++ B)) l m)

abbrev bottleGD : GD (uGear p k σ A [x,y] [y,x] B l) := (action p k σ h h').gd

/-- Action arrow after Frobenius. -/
def dry : (bottleGD p k σ h h').arr ⟶ isoJet p k n E m :=
  pb.fst .. ≫ isoJet.F p k n m 1 σ

variable {p k σ}
    {R : CommAlgCat.{0} k}
    {z z' : uGear p k σ A [x,y] [y,x] B l R} {a : (bottleGD p k σ h h').arr R}

open isoJet

set_option backward.isDefEq.respectTransparency.types false in
lemma seat_carry (he : (bottleGD p k σ h h').Edge a z z') (t i : Bool) :
    CanShift l ((dry p k σ h h').app a) ((bottleSeat _ _ _ _ _ _ _ _ t i).app z) ∧
    ∃ e, carry ((dry p k σ h h').app a) ((bottleSeat _ _ _ _ _ _ _ _ t i).app z) e =
      (bottleSeat _ _ _ _ _ _ _ _ t i).app z' := by
  obtain ⟨rfl,rfl⟩ := he
  change CanShift _ _ ((bottleSeat _ _ _ _ _ _ _ _ t i).app a.val.2) ∧
    ∃ e, carry _ ((bottleSeat _ _ _ _ _ _ _ _ t i).app a.val.2) e =
      (bottleSeat _ _ _ _ _ _ _ _ t i).app (half h h' _ _ a.2)
  cases t
  · obtain ⟨j,q⟩ := seat_old p k σ A B x y l i
    rw [q]
    simp only [Space.comp_app, half_fst, returnLeg.path_app, path_move, chain.vertex_app,
      transport_v]
    exact ⟨canShift_v (src_link _ ((fst ..).app a.val.2) a.2) h j, live h _ ((fst ..).app a.val.2) a.2 j,rfl⟩
  · obtain ⟨j,q⟩ := seat_new p k σ A B x y l i
    rw [q]
    simp only [Space.comp_app, half_snd, returnLeg.path_app, path_move, chain.vertex_app,
      transport_v]
    exact ⟨canShift_v (src_link _ ((snd ..).app a.val.2) a.2) h' j,live h' _ ((snd ..).app a.val.2) a.2 j,rfl⟩

variable [PerfectRing R p]
open _root_.OAI.NumberTheory.Langlands.Witt GhostSystem.Lat

lemma seat_act (he : (bottleGD p k σ h h').Edge a z z')
    {g} (r : Imprint ((dry p k σ h h').app a) g) (t i : Bool) :
    ((pair.pen p k x y t i).atPt ((core ..).app z)).gauge (g y.factor) =
      (pair.pen p k x y t i).atPt ((core ..).app z') := by
  obtain ⟨e,eq⟩ := (seat_carry h h' he t i).2
  exact (r.carries _ e y.factor).trans (congrArg (fun s => lat.lattice (s y.factor)) eq)

variable (p k σ)

def pass (hl : 0 < l) (t : Bool) :
    Passport (pair.pen p k x y t y.down) (pair.pen p k x y t (!y.down))
      (core p k σ A [x,y] [y,x] B l) (bottleGD p k σ h h') where
  rep a g := ∃ G, Imprint ((dry p k σ h h').app a) G ∧ g = G y.factor
  cover a := by
    obtain ⟨G,r⟩ := imprint (hl.trans_le h.le) ((dry p k σ h h').app a)
    exact ⟨_, G,r,rfl⟩
  map φ := by
    rintro a g ⟨G,r,rfl⟩
    rw [Hom.naturality]
    exact ⟨_,r.map φ,rfl⟩
  comp {R} _ {a b} e := by
    rintro g g' ⟨G,r,rfl⟩ ⟨G',r',rfl⟩
    refine ⟨G'*G, ?_,rfl⟩
    have lnk : (tgt ..).app a.val.1 = (src ..).app b.val.1 := (action p k σ h h').link a b e
    have lk : (tgt ..).app ((F p k n m 1 σ).app a.val.1) =
        (src ..).app ((F p k n m 1 σ).app b.val.1) := by
      erw [← Space.comp_app, ← Space.comp_app _ (src ..), F_tgt, F_src, Space.comp_app, lnk]; rfl
    change Imprint ((F p k n m 1 σ).app (follow _ _ lnk)) _
    rw [F_follow _ _ _ _ _ lk]
    exact r.follow r' _
  top he := by
    rintro ⟨G,r,rfl⟩
    exact seat_act h h' he r _ _
  bot he := by
    rintro ⟨G,r,rfl⟩
    exact seat_act h h' he r _ _
  agree he := by
    rintro ⟨G,r,rfl⟩ ⟨G',r',rfl⟩ v hv
    apply (pair.pen_down p k x y t).shrink_le _
    have w := (seat_carry h h' he t y.down).1
    have s := (r.agree r' w y.factor).sub 1 (by simpa using (Order.succ_le_of_lt hl)) v hv
    unfold GhostSystem.Lat.shrink
    simp only
    rw [← seat_act h h' he r]
    exact s

variable (hl : 0 < l)

@[instance_reducible]
def page (t : Bool) : EQC (bottleGD p k σ h h') :=
  (pass p k σ h h' hl t).descend (pair.pen_down p k x y t).le

variable {p k σ} in
lemma page_act (he : (bottleGD p k σ h h').Edge a z z')
    {g} (r : Imprint ((dry p k σ h h').app a) g) (t : Bool) (v) :
    (page p k σ h h' hl t).act he (pair.writePage t ((core ..).app z) v) =
    pair.writePage t ((core ..).app z') ⟨_,gmem (seat_act h h' he r t y.down) v⟩ :=
  (pass p k σ h h' hl t).act_proj _ _ ⟨_,r,rfl⟩ _

def dab (t : Bool) : page p k σ h h' hl t ⟶ page p k σ h h' hl (!t) :=
  EQC.ofPerfect p ((QC.pull (core ..)).map (pair.dab p k x y t)) (by
    intro R _ z z' a e m
    obtain ⟨g,r⟩ := imprint (hl.trans_le h.le) ((dry p k σ h h').app a)
    obtain ⟨v,eq⟩ := (pair.pen p k x y t y.down).surj_proj _ (pair.pen_down _ _ _ _ t).le
      ((core ..).app z) m
    subst m
    change (pair.dab p k x y t).app ((core ..).app z') ((page p k σ h h' hl t).act e (pair.writePage t _ v)) =
      (page p k σ h h' hl (!t)).act e ((pair.dab p k x y t).app ((core ..).app z) (pair.writePage t _ v))
    rw [page_act h h' hl e r,pair.dab_writePage,pair.dab_writePage,page_act h h' hl e r]
    apply congrArg
    apply Subtype.ext
    exact (map_nsmul _ _ _).symm)

abbrev pageBund (t : Bool) : EQC.Bund (bottleGD p k σ h h') :=
  ⟨page p k σ h h' hl t, (pair.page_rank p k x y t).isBundle.pull (core ..)⟩

abbrev bottle (t : Bool) : EQC (bottleGD p k σ h h') :=
  EQC.homObj (pageBund p k σ h h' hl t) (page p k σ h h' hl (!t))

variable {p k σ}

abbrev blot (t : Bool) : (bottle p k σ h h' hl t).val.Sec :=
  (pair.blot p k x y t).pull (core ..)

omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] [PerfectRing R p] in
private lemma act_note {X : Space k} {G : GD X} (M : EQC.Bund G) (N : EQC G)
    (f : M.obj ⟶ N) {z z' : X R} {b} (e : G.Edge b z z') :
    (EQC.homObj M N).act e ((QC.homNote M.val f.hom).eval z) =
      (QC.homNote M.val f.hom).eval z' := by
  refine QC.happ_ext (E := M.val) (N := N.val) (x := z') fun v => ?_
  obtain ⟨w,rfl⟩ := (M.obj.act_bij e).2 v
  exact (EQC.happ_act M N e _ w).trans (f.app_act e w).symm

omit [PerfectRing R p] in
lemma act_blot (he : (bottleGD p k σ h h').Edge a z z') (t : Bool) :
    (bottle p k σ h h' hl t).act he ((blot h h' hl t).eval z) =
      (blot h h' hl t).eval z' :=
  act_note (pageBund p k σ h h' hl t) _ (dab p k σ h h' hl t) he

end OAI.NumberTheory.Langlands.LatticeModifications.uGear
