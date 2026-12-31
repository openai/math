module

public import OAI.NumberTheory.Langlands.LatticeModifications.StampKey
public import OAI.NumberTheory.Langlands.LatticeModifications.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedRotation

/-!
# Transfer between marker ranges

Bundle the levels (`SlotLevel`), and define geometric transfer. The high
leg is a restriction to a low radius. A criterion `Transfer.aligned_iff`
lets one test at any pair of marked points by matching the atlas data,
marked outputs, and keys.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {u v w : List (Step n E)}
    {A B : CommAlgCat.{0} k} {X Y : Space k}

structure SlotLevel (w : List (Step n E)) where
  a : ℕ
  t : ℕ
  l : ℕ
  s : ℕ
  range : MarkRange w a t l
  room : uAtlas.Room w l s

namespace uBranch

variable {L : SlotLevel v} {H : SlotLevel w}
    {b : uAtlas p k σ w H.l ⟶ uAtlas p k σ v L.l}

variable (L H) in
/-- From low to high (groupoid map high to low). -/
structure Transfer
    {b : uAtlas p k σ w H.l ⟶ uAtlas p k σ v L.l}
    (F : GD.Map (uAtlas.action p k σ H.room).gd (uAtlas.action p k σ L.room).gd b) where
  back : marked p k σ v ⟶ marked p k σ w
  mono : Mono back
  put : bounded p k σ v L.a ⟶ bounded p k σ w H.a
  put_ι : put ≫ bounded.ι .. = bounded.ι .. ≫ back
  keyFn {A : CommAlgCat.{0} k} : uBranch p k σ w H.t H.l A → isoJet p k n E L.t A

  lo : over H.t H.l (put ≫ bounded.ι ..) ⟶ piece p k σ v L.a L.t L.l
  lo_equivariant :
    (rel H.range (bounded.ι_mapsBounded.comp put) H.room).Equivariant
      (pieceRel p k σ L.range L.room) F lo
  lo_snd : lo ≫ pb.snd .. = pb.snd ..
  lo_key {A : _} (d : over H.t H.l (put ≫ bounded.ι ..) A) :
    (tagKey ..).app (lo.app d) = keyFn d.val.1

namespace Transfer

variable {F : GD.Map (uAtlas.action p k σ H.room).gd (uAtlas.action p k σ L.room).gd b}
    (r : Transfer L H F)

abbrev source := over H.t H.l (r.put ≫ bounded.ι ..)

abbrev act := rel H.range (bounded.ι_mapsBounded.comp r.put) H.room

abbrev hi : r.source ⟶ piece p k σ w H.a H.t H.l := map _ _ r.put rfl

lemma hi_equivariant :
    r.act.Equivariant (pieceRel p k σ H.range H.room) (GD.refl _) r.hi :=
  rel_map ..

structure Aligned (x : uBranch p k σ v L.t L.l A) (y : uBranch p k σ w H.t H.l A) : Prop where
  atlas : (uBranch.atlas ..).app x = b.app ((uBranch.atlas ..).app y)
  result : r.back.app ((uBranch.result ..).app x) = (uBranch.result ..).app y
  key : (uBranch.key ..).app x = r.keyFn y


lemma aligned_lo (d : r.source A) :
    r.Aligned ((pb.fst ..).app (r.lo.app d)) ((pb.fst ..).app (r.hi.app d)) where
  atlas := r.lo_equivariant.over d
  result := by
    refine (congrArg _ (r.lo.app d).property).trans ?_
    change r.back.app ((bounded.ι ..).app ((pb.snd ..).app (r.lo.app d))) =
      (uBranch.result ..).app d.val.1
    rw [← Space.comp_app, ← r.put_ι,← Space.comp_app r.lo,r.lo_snd]
    exact d.property.symm
  key := r.lo_key d

lemma unique_aligned {x x' : uBranch p k σ v L.t L.l A} {y}
    (h : r.Aligned x y) (h' : r.Aligned x' y) : x = x' :=
  ext (h.atlas.trans h'.atlas.symm)
    ((Space.mono_iff_injective _).mp r.mono A (h.result.trans h'.result.symm))
    (h.key.trans h'.key.symm)

lemma aligned_iff {x : uBranch p k σ v L.t L.l A} {y : uBranch p k σ w H.t H.l A}
    (h : r.Aligned x y) (d : piece p k σ v L.a L.t L.l A) :
    (pb.fst ..).app d = x ↔ ∃ z, r.lo.app z = d ∧ (pb.fst ..).app (r.hi.app z) = y := by
  constructor
  · rintro rfl
    let z : r.source A := ⟨(y,d.val.2),by rw [r.put_ι,Space.comp_app, ← d.property]; exact h.result.symm⟩
    refine ⟨z,Subtype.ext (Prod.ext (r.unique_aligned (r.aligned_lo z) h)
      (congrArg (fun k => Hom.app k z) r.lo_snd)),rfl⟩
  · rintro ⟨z,rfl,rfl⟩
    exact r.unique_aligned (r.aligned_lo z) h

end Transfer

variable (p k σ)

def lowerTransfer (L H : SlotLevel w) (ea : L.a ≤ H.a)
    (et : (L.t : ℕ∞) ≤ H.t) (el : (L.l : ℕ∞) ≤ H.l) (es : (L.s : ℕ∞) ≤ H.s) :
    Transfer L H (uAtlas.lowerGD p k σ H.room L.room el es) where
  back := 𝟙 _
  mono := inferInstance
  put := bounded.expand p k σ w ea
  put_ι := rfl
  keyFn d := (isoJet.lower et).app ((key ..).app d)
  lo := lowerOver (bounded.ι ..) et el
  lo_equivariant := rel_lower (H.range.smaller ea) bounded.ι_mapsBounded H.room L.range L.room et el es
  lo_snd := rfl
  lo_key _ := rfl

def turnTransfer (L : SlotLevel (v.map (Step.map σ) ++ u)) (H : SlotLevel (u++v))
    (ea : v.length + L.a ≤ H.a)
    (et : (L.t : ℕ∞) ≤ H.t) (el : uAtlas.Room v L.l H.l) (es : uAtlas.Room v L.s H.s) :
    Transfer L H (uAtlas.rotateMap p k σ el H.room L.room es) where
  back := marked.unrotate ..
  mono := by unfold marked.unrotate; infer_instance
  put := bounded.unrotate p k σ u v ea
  put_ι := rfl
  keyFn d := (isoJet.lower et).app ((key ..).app d)
  lo := turnDown el H.range (bounded.ι_mapsBounded.comp _) (by simp) et

  lo_equivariant := turnDown_equivariant el H.range (bounded.ι_mapsBounded.comp _)
    (by simp) et L.range bounded.ι_mapsBounded H.room L.room es
  lo_snd := rfl
  lo_key _ := rfl

variable {p k σ} {j : J p k n σ}

def stampTransfer (L H : SlotLevel w) (ea : j.Allows L.a H.a)
    (et : j.Stamp H.t L.t) (el : (L.l : ℕ∞) ≤ H.l) (es : (L.s : ℕ∞) ≤ H.s) :
    Transfer L H (uAtlas.lowerGD p k σ H.room L.room el es) where
  back := marked.translate j w
  mono := inferInstance
  put := bounded.translate w ea
  put_ι := rfl
  keyFn d := castAfter _ _ (stampCan et d)
  lo := stampDown et rfl el
  lo_equivariant := stampDown_equivariant et rfl H.range (bounded.ι_mapsBounded.translate ea)
    L.range bounded.ι_mapsBounded H.room L.room el es
  lo_snd := rfl
  lo_key d := by
    change (isoJet.lower ..).app _ = _
    rw [isoJet.lower_refl]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
