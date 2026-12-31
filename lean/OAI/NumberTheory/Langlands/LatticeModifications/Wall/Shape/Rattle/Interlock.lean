module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Balm
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.Pepper
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Fillet

/-! # The two page bases with the required section readout -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open _root_.CategoryTheory
open AG Space EQC uGear

variable {R : Roster} {S : Shape R} {r : S.Rattle}
    {i : R.I} {a : TipData R.n R.E}
    (h : (r.tip i).info = some a)
    {l l' m s : ℕ∞}
    (k : S.Fits m l) (k' : r.dst.Fits m l')
    (hs : S.throttle m = s) (hs' : r.dst.throttle m = s)

local notation "hw" => Profile.Tip.src (r.tip i) h
local notation "hw'" => Profile.Tip.tgt (r.tip i) h
local notation "ra" => roomLeft h hs
local notation "rb" => roomRight h hs'
local notation "bloc" => equivariant_fst R.p R.k R.σ ra rb
local notation "bloc'" => equivariant_snd R.p R.k R.σ ra rb
local notation "wheelhouse" => uGear R.p R.k R.σ a.pre [a.x,a.y] [a.y,a.x] a.post m

open Profile Exchange

local notation "L" => Tip.snd (r.tip i) h
local notation "N" => Tip.fst (Tip.symm (r.tip i)) (Tip.symm_some (r.tip i) h)

private lemma stitchLeft : Stitch i L hw hs (bloc).map false where
  leg := Tip.word_snd _ h
  rank := a.ry
  root _ := rfl
  legs u := by
    simp only [bottleSeat, uGear.core, pair.side, Bool.false_eq_true, ↓reduceIte, Category.assoc,
      gear.condition_assoc]
    erw [fst_path_assoc]
    cases u <;> rfl

private lemma stitchRight : Stitch (S := r.dst) i N hw' hs' (bloc').map true where
  leg := (r.tip i).symm.word_fst ((r.tip i).symm_some h)
  rank := a.ry
  root _ := rfl
  legs u := by
    simp only [bottleSeat, uGear.core, pair.side, ↓reduceIte, Category.assoc,
      ← gear.snd_mid_assoc]
    cases u <;> rfl

section
variable {A : R.Alg} {x : S.atlas ⊤ A} {y : r.dst.atlas ⊤ A}

local notation "U" => Ground.unjet R.toGround A
local notation "X" => VertexData.map U (x i)
local notation "Y" => VertexData.map U (y i)
local notation "W" => WittVector R.p A

private lemma reg [PerfectRing A R.p] : IsRegular (R.p : W) := by
  have g : IsRegular (R.p : Ghost R.p A) := by
    rw [← Lat.power_one]
    exact (Units.isUnit _).isRegular
  constructor
  · intro x y e
    apply Ghost.witt_injective
    apply g.left
    simpa using congrArg (algebraMap W (Ghost R.p A)) e
  · intro x y e
    apply Ghost.witt_injective
    apply g.right
    simpa using congrArg (algebraMap W (Ghost R.p A)) e

private lemma joins (j : r.Joins 0 x y) (i : R.I) :
    (r.tip i).Joins (fun _ => (R.p : W)) (VertexData.map U (x i)) (VertexData.map U (y i)) :=
  (j i).map _ fun _ => by
    change U (R.tag ⊤ 0) = _
    simp [Ground.tag]

private lemma constant :
    WittVector.constantCoeff.comp U = (R.res₁ A).comp (JetRing.lower le_top) := by
  ext t
  obtain ⟨w,rfl⟩ := JetRing.of_surjective t
  simp [Ground.res₁,R.unjet_of,JetRing.lower_of,JetRing.residue_of]

local notation "d" => Tip.square (r.tip i) h X Y

private lemma acrylic_witt :
    r.acrylic h ((S.forget le_top).app x) ((r.dst.forget le_top).app y) =
      WittVector.constantCoeff (a.speck d R.p) := by
  rw [acrylic_speck,square_forget,← a.speck_map,map_natCast,ZeroCast.eq_zero A R.p,Tip.square_map]
  change _ = a.speck ((r.square h x y).map (WittVector.constantCoeff.comp U)) 0
  rw [constant]; rfl

private lemma ink_mint [PerfectRing A R.p] (j : r.Joins 0 x y)
    (z : wheelhouse A) (u : Mint z false) (v : Mint z true)
    (hu : u.frame = lace i L x a.y.down) (hv : v.frame = lace i N y a.y.down) :
    Smear R.p R.k R.σ ra rb k.pos z u.seed v.seed
      (r.acrylic h ((S.forget le_top).app x) ((r.dst.forget le_top).app y)) := by
  have j' := joins j i
  erw [acrylic_witt, TipData.speck,TipData.squareTone, Smear]
  cases e : a.y.down
  · rw [e] at hu hv
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Square.KT_diag (j'.valid h) reg]
    refine u.dab_seed ra rb k.pos v ?_
    rw [hu,hv]
    exact j'.ink_out h
  · rw [e] at hu hv
    simp only [↓reduceIte]
    refine v.dab_seed ra rb k.pos u ?_
    rw [hu,hv]
    exact j'.ink_in h

end

public theorem balm : Nonempty (Balm h k k' hs hs') := by
  obtain ⟨u,e⟩ := Stitch.fillet k (stitchLeft h hs hs') (fits_rawPos k)
  obtain ⟨v,f⟩ := Stitch.fillet k' (stitchRight h hs hs') (fits_rawPos k')
  refine ⟨u,v,fun j z p q => ?_⟩
  obtain ⟨_,_,e₁⟩ := e _ _ p
  obtain ⟨_,_,e₂⟩ := f _ _ q
  rw [e₁,e₂]
  exact ink_mint h k hs hs' j _ _ _ ‹_› ‹_›

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
