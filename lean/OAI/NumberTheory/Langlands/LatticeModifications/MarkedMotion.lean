module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkRange
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect
public import OAI.NumberTheory.Langlands.LatticeModifications.CastAfter
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasMotion

/-! # Action of isomorphism jets on branches -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k} {A B : CommAlgCat.{0} k} {a : ℕ} {t l m : ℕ∞}

lemma Witness.key_bound {d : dataSpace p k σ w t l A} {x b}
    (hd : Witness d x b) (hb : (marked.piece p k σ w a).mem d.2.1) :
    Within a d.1.base ((tgt ..).app d.2.2) := by
  rw [marked.piece_mem, hd.endpoint] at hb
  rw [hd.key, tgt_ofGauge]
  simpa [← Gr.Ac.mul_act,Gr.Ac.one_act] using hb.map (latSpace.shrinkHom_ghost x⁻¹)

section
variable (h : uAtlas.Room w l m) (j : isoJet p k n E m A)
    (d : dataSpace p k σ w t l A)
    (e : (src ..).app j = d.1.base) (c : CanShift t j ((tgt ..).app d.2.2))

include h e c in
def moveData : dataSpace p k σ w t l A :=
  (uAtlas.move h j d.1 e, d.2.1, castAfter d.2.2 j c)

lemma map_moveData (φ : A ⟶ B) :
    (dataSpace ..).map φ (moveData h j d e c) =
      moveData h ((isoJet ..).map φ j) ((dataSpace ..).map φ d)
        (by rw [Hom.naturality, e]; rfl)
        (by change CanShift _ _ ((tgt ..).app ((isoJet ..).map φ _)); rw [Hom.naturality]
            exact c.map φ) :=
  Prod.ext (uAtlas.map_move ..) (Prod.ext rfl (map_castAfter ..))

lemma moveData_witness {x b} (hd : Witness d x b) {L g} (hj : j = ofGauge m L g) :
    Witness (moveData h j d e c) (x * g⁻¹) ((fx σ g * b) * g⁻¹) := by
  subst j
  have hfx : fx σ (x * g⁻¹) = fx σ x * (fx σ g)⁻¹ := by
    rw [fx,(ghostGauge.isHom_F ..).mul,(ghostGauge.isHom_F ..).inv]
  constructor
  · exact uAtlas.clutch_move_ofGauge _ _ _ rfl hd.clutch
  · simp only [moveData, hd.key, castAfter_ofGauge, mul_inv_rev, inv_inv]
  · simp only [moveData, hd.mark, castAfter_ofGauge,hfx]
    congr 1
    group
  · simp only [moveData, hd.path, hfx]
    rw [uAtlas.path_move_ofGauge _ _ _ rfl, ← Gr.Ac.mul_act, mul_assoc,
        inv_mul_cancel, mul_one]
  · rw [src_ofGauge] at e
    simp only [moveData, hd.endpoint, uAtlas.base_move, tgt_ofGauge, ← Gr.Ac.mul_act, e,
               mul_assoc,inv_mul_cancel,mul_one]

lemma key_bound (hd : (locus ..).mem d) (hb : (marked.piece p k σ w a).mem d.2.1) :
    Within a d.1.base ((tgt ..).app d.2.2) := by
  refine latSpace.within_local ((locally_witness hd).mono ?_)
  rintro B φ ⟨x,b,h⟩
  rw [← Hom.naturality]
  exact h.key_bound ((marked.piece ..).map φ hb)

lemma moveData_mem (hd : (locus ..).mem d) :
    (locus ..).mem (moveData h j d e c) := by
  refine perfectGen_saturated _ _
    (((locally_witness hd).and (locally_gauge j)).mono ?_)
  rintro B φ ⟨⟨x,b,h⟩,⟨L,g,hg⟩⟩
  rw [map_moveData]
  exact (moveData_witness _ _ _ _ _ h hg.symm).mem

end

/-- The key on the universal branch over a given map. -/
abbrev tagKey (t l : ℕ∞) (f : X ⟶ marked p k σ w) :
    over t l f ⟶ isoJet p k n E t :=
  pb.fst .. ≫ key ..

variable {f : X ⟶ marked p k σ w}

omit [Finite E] in
lemma over_ext {d d' : over t l f A} (ha : (project ..).app d = (project ..).app d')
    (hs : (tagKey ..).app d = (tagKey ..).app d') (hb : d.val.2 = d'.val.2) : d = d' :=
  Subtype.ext (Prod.ext (ext ha (d.property.trans (hb ▸ d'.property.symm)) hs) hb)

variable (r : MarkRange w a t l) (hf : marked.MapsBounded f a)
    (h : uAtlas.Room w l m) (j : isoJet p k n E m A)
    (d : over t l f A)
    (e : (src ..).app j = ((project ..).app d).base)
include r hf h e

lemma canShift : CanShift t j ((tgt ..).app ((tagKey ..).app d)) :=
  ⟨a, by
    rw [e]
    refine key_bound _ d.val.1.property ?_
    change (marked.piece ..).mem ((result ..).app d.val.1)
    rw [d.property]
    exact hf _, r.clutch.trans h.le⟩

def move : over t l f A :=
  ⟨(⟨_, moveData_mem h j _ e (canShift r hf h j d e) d.val.1.property⟩, d.val.2),
   d.property⟩

lemma project_move :
    (project ..).app (move r hf h j d e) = uAtlas.move h j ((project ..).app d) e := rfl

lemma tagKey_move :
    (tagKey ..).app (move r hf h j d e) =
      castAfter ((tagKey ..).app d) j (canShift r hf h j d e) := rfl

lemma snd_move : (move r hf h j d e).val.2 = d.val.2 := rfl
lemma map_move (φ : A ⟶ B) :
    (over ..).map φ (move r hf h j d e) =
      move r hf h ((isoJet ..).map φ j) ((over ..).map φ d)
        (by rw [Hom.naturality,e]; rfl) :=
  Subtype.ext (Prod.ext (Subtype.ext (map_moveData ..)) rfl)

omit e in
lemma move_refl (L : latSpace p k n E A) (e') :
    move r hf h ((isoJet.refl ..).app L) d e' = d := by
  apply over_ext
  · rw [project_move,uAtlas.move_refl]
  · rw [tagKey_move,castAfter_refl]
  · rfl

lemma move_follow (s : isoJet p k n E m A) (es e₁ e₂) :
    move r hf h (follow j s es) d e₁ =
      move r hf h s (move r hf h j d e) e₂ := by
  apply over_ext
  · simp only [project_move]
    exact uAtlas.move_follow ..
  · simp only [tagKey_move]
    exact castAfter_follow ..
  · rfl

lemma lowerOver_move {t' l' m' : ℕ∞} (r' : MarkRange w a t' l')
    (h' : uAtlas.Room w l' m') (ht : t' ≤ t) (hl : l' ≤ l) (hm : m' ≤ m) (e') :
    (lowerOver f ht hl).app (move r hf h j d e) =
      move r' hf h' ((isoJet.lower hm).app j) ((lowerOver f ht hl).app d) e' := by
  apply over_ext
  · rw [project_move]
    exact uAtlas.lower_move h j _ e h' hl hm _
  · rw [tagKey_move]
    exact lower_castAfter _ _ _ ht hm _
  · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
