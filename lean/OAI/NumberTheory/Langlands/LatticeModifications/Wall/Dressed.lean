module

public import OAI.NumberTheory.Langlands.AG.GD.Extraction
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lead
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Splice
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Dress frames to extract a moving arrow

On a cartesian test over the residual wall, suppose frames have been
chosen equivariantly at each vertex and auxiliary. We give extraction
in the sense needed for tiles. Independently chosen frames need not
produce a valid actor for a moving arrow (a change of gauge).
We first transport them so as to have choices at every physical
endpoint for the actor. The resulting would-be actor transforms by
left multiplication, and we shift to make it the identity at a given
point. Then, on an invariant principal open neighborhood, we splice
each pair of frames into one satisfying the edge condition, without
losing the transformation law.
-/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Step

variable {R : Roster} {S : Shape R} {l : ℕ∞} {A B : R.Alg}

@[expose] public def Ground.digit₀ (R : Ground) (hl : 0 < l) (A : R.Alg) : R.Jet l A →+* A :=
  (core.proj R.p A).hom.toRingHom.comp (JetRing.residue hl)

public lemma Ground.map_digit₀ (G : Ground) (hl : 0 < l) {A B : G.Alg}
    (φ : A ⟶ B) (x : G.Jet l A) :
    φ (G.digit₀ hl A x) = G.digit₀ hl B (G.jetMap l φ x) := by
  obtain ⟨x,rfl⟩ := JetRing.of_surjective x
  simp only [digit₀, jetMap, RingHom.comp_apply, JetRing.residue_of, JetRing.map_of,
    WittVector.map_coeff]
  exact congrArg (fun z : G.Coord A ⟶ B => z (x.coeff 0)) (core.map_proj G.p φ).symm

public lemma Ground.unit_digit₀ (G : Ground) (hl : 0 < l) {A : G.Alg} {x : G.Jet l A}
    (h : IsUnit (G.digit₀ hl A x)) : IsUnit x :=
  (JetRing.isUnit_iff hl x).mpr (core.isUnit_of_proj _ h)

namespace Shape.Actor

lemma map_tag (φ : A ⟶ B) (j : S.Panel) :
    R.jetMap l φ (S.tags l 0 j) = S.tags l 0 j := by
  rw [← S.map_input_zero φ]
  exact R.map_tag l φ 0

def knot (a : S.Actor l A) (j : S.Panel) : R.Jet l A :=
  ((S.profile j.1).step j.2).spliceDen (S.tags l 0 j)
    ((a j.1).1 j.2).1 ((a j.1).1 j.2).2

def girdle (hl : 0 < l) (a : S.Actor l A) : A :=
  R.digit₀ hl A (∏ j, knot a j)

variable {hl : 0 < l}

lemma knot_unit (a : S.Actor l A) (h : IsUnit (girdle hl a)) (j) :
    IsUnit (knot a j) :=
  isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
    (R.unit_digit₀ hl h)

lemma map_girdle (hl : 0 < l) (a : S.Actor l A) (φ : A ⟶ B) :
    φ (girdle hl a) = girdle hl (Actor.map φ a) := by
  unfold girdle
  rw [Ground.map_digit₀,map_prod]
  refine congrArg _ (Finset.prod_congr rfl (fun j _ => ?_))
  unfold knot
  rw [map_spliceDen,map_tag]
  rfl

lemma girdle_one (hl : 0 < l) : girdle hl (1 : S.Actor l A) = 1 := by
  have h (j : S.Panel) : knot (1 : S.Actor l A) j = 1 := spliceDen_one _ _
  simp [girdle,h]

lemma girdle_mul (hl : 0 < l) (a b : S.Actor l A) (hb : b.Fits 0) :
    girdle hl (b * a) = girdle hl a := by
  unfold girdle
  refine congrArg _ (Finset.prod_congr rfl (fun j _ => ?_))
  exact spliceDen_inv _ _ (hb j.1 j.2)

def panel (a : S.Actor l A) (h : IsUnit (girdle hl a)) (i) (j : (S.profile i).Panel) :
    ((S.profile i).step j).Edge (S.tags (A := A) l 0 ⟨i,j⟩) :=
  splice _ _ (knot_unit a h ⟨i,j⟩)

def gird (a : S.Actor l A) (h : IsUnit (girdle hl a)) : S.Actor l A :=
  fun i => (fun j => (panel a h i j).val, (a i).2)

lemma gird_fits (a : S.Actor l A) (h : IsUnit (girdle hl a)) : (gird a h).Fits 0 :=
  fun i j => (panel a h i j).property

lemma map_gird (a : S.Actor l A) (h : IsUnit (girdle hl a)) (φ : A ⟶ B)
    (h' : IsUnit (girdle hl (Actor.map φ a))) :
    Actor.map φ (gird a h) = gird (Actor.map φ a) h' := by
  funext i
  refine Prod.ext (funext fun j => ?_) rfl
  change (Edge.map (R.jetMap _ φ) (map_tag φ _) (panel a h i j)).val = (panel _ h' i j).val
  exact congrArg Subtype.val (map_splice _ _ _ _ _ _)

lemma gird_mul (a b : S.Actor l A) (h : IsUnit (girdle hl a)) (hb : b.Fits 0)
    (h' : IsUnit (girdle hl (b*a))) : gird (b*a) h' = b * gird a h := by
  funext i
  refine Prod.ext (funext fun j => ?_) rfl
  let e : ((S.profile i).step j).Edge _ := ⟨(b i).1 j, hb i j⟩
  change (panel _ h' i j).val = (e * panel a h i j).val
  exact congrArg Subtype.val (splice_cov _ _ e _ _)

end Shape.Actor

namespace Shape

variable {X : Space R.k} {G : GD X} {f : X ⟶ S.atlas l}

public structure Dress (F : G.Map (S.gd l) f) {n : ℕ} {E : Type} (v : S.Lead n E) where
  frame {A : R.Alg} (x : X A) : Gauge n E (R.Jet l A)
  map {A B : R.Alg} (φ : A ⟶ B) (x : X A) : Gauge.map (R.jetMap l φ) (frame x) = frame (X.map φ x)
  act {A : R.Alg} (a : G.arr A) :
    frame (G.tgt.app a) = v.act (F.arr.app a).actor * frame (G.src.app a)

structure Loose (F : G.Map (S.gd l) f) where
  actor {A : R.Alg} (x : X A) : S.Actor l A
  map {A B : R.Alg} (φ : A ⟶ B) (x : X A) : Actor.map φ (actor x) = actor (X.map φ x)
  act {A : R.Alg} (a : G.arr A) :
    actor (G.tgt.app a) = (F.arr.app a).actor * actor (G.src.app a)

variable {F : G.Map (S.gd l) f}

def Dress.src {i j} (d : Dress F (S.prevLead i j)) : Dress F (S.srcLead i j) where
  frame x := ((f.app x i).before j)⁻¹ * d.frame x
  map φ x := by rw [map_mul,map_inv,d.map,f.naturality]; rfl
  act a := by
    rw [d.act,←mul_assoc,←mul_assoc]
    congr 1
    rw [inv_mul_eq_iff_eq_mul,←mul_assoc,eq_mul_inv_iff_mul_eq]
    rw [← F.src, ← F.tgt]
    exact S.pass_before i j (F.arr.app a).fits _

def Dress.last {i} (d : Dress F (S.vertexLead i (Fin.last _))) : Dress F (S.endLead i) where
  frame x := ((f.app x i).last)⁻¹ * d.frame x
  map φ x := by rw [map_mul,map_inv,d.map,f.naturality]; rfl
  act a := by
    rw [d.act,←mul_assoc,←mul_assoc]
    congr 1
    rw [inv_mul_eq_iff_eq_mul,←mul_assoc,eq_mul_inv_iff_mul_eq]
    rw [← F.src, ← F.tgt]
    exact S.pass_last i (F.arr.app a).fits _

lemma exists_loose
    (vertex : ∀ i v, Dress F (S.vertexLead i v))
    (aux : ∀ i j, Dress F (S.dstLead i (.inr j))) :
    Nonempty (Loose F) := by
  let prev (i) (j) : Dress F (S.prevLead i j) :=
    match j with
    | .inl t => vertex i t.castSucc
    | .inr _ => { frame := fun _ => 1, map := fun _ _ => map_one _,
                  act := fun _ => (mul_one _).symm }
  let dst (i) (j) : Dress F (S.dstLead i j) :=
    match j with
    | .inl t => vertex i t.succ
    | .inr t => aux i t
  let finish (i) := (vertex i (Fin.last _)).last
  exact ⟨{
    actor := fun x i => (fun j => ((prev i j).src.frame x, (dst i j).frame x), (finish i).frame x)
    map := fun φ x => funext fun i => Prod.ext
      (funext fun j => Prod.ext ((prev i j).src.map φ x) ((dst i j).map φ x))
      ((finish i).map φ x)
    act := fun a => funext fun i => Prod.ext
      (funext fun j => Prod.ext ((prev i j).src.act a) ((dst i j).act a))
      ((finish i).act a) }⟩

namespace Loose

open Langlands

variable (d : Loose F)

include d

lemma normalize (x : X (baseAlg R.k)) : ∃ d' : Loose F, d'.actor x = 1 := by
  let b A := Actor.map (fromBase A) (d.actor x)⁻¹
  let d' : Loose F := {
    actor := fun y => d.actor y * b _
    map := by
      intro A B φ y
      rw [map_mul,d.map]
      unfold b
      rw [← Actor.map_comp]
      rw [fromBase_comp]
    act := fun a => by rw [d.act,mul_assoc]
  }
  refine ⟨d',?_⟩
  change d.actor x * Actor.map (fromBase _) (d.actor x)⁻¹ = _
  rw [fromBase_baseAlg,Actor.map_id,mul_inv_cancel]

variable (hl : 0 < l)

def den : (QC.unit X).Sec :=
  ⟨fun x => (d.actor x).girdle hl,
    by rintro A B x _ φ rfl; exact ((d.actor x).map_girdle hl φ).trans (by rw [d.map])⟩

lemma cut : (0 : EPic G).Cut (d.den hl).nonvanishing := by
  refine ⟨ELine.one G,rfl,_,?_,rfl⟩
  intro A x y a h
  change (d.actor x).girdle hl = (d.actor y).girdle hl
  rw [← h.src, ← h.tgt]
  rw [d.act, Actor.girdle_mul _ _ _ (F.arr.app a).fits]

lemma open_unit (x : (X.onSet (d.den hl).nonvanishing).space A) :
    IsUnit ((d.actor x.val).girdle hl) := by
  by_contra hn
  obtain ⟨m,hm,h'⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn)
  have h := h' (Ideal.subset_span (Set.mem_singleton _))
  let p : PrimeSpectrum A := ⟨m,hm.isPrime⟩
  obtain ⟨t,ht⟩ := ((d.den hl).point_mem_nonvanishing (ELine.one G).isLine.isBundle x.val p).mp
    (x.property p)
  apply ht
  generalize hr : (d.actor x.val).girdle hl = r at h
  change t ((d.actor x.val).girdle hl) ∈ m
  rw [hr]
  have e : t r = r * t 1 := by simpa using! t.map_smul r (1:A)
  exact e.symm ▸ Ideal.mul_mem_right _ _ h

def changeFrame (x : (X.onSet (d.den hl).nonvanishing).space A) :=
  (d.actor x.val).gird (d.open_unit hl x)

def shift : (X.onSet (d.den hl).nonvanishing).space ⟶ (S.gd l).arr where
  app x := ⟨f.app x.val,(d.changeFrame hl x)⁻¹, (Actor.gird_fits _ _).inv⟩
  naturality φ x := by
    refine Wall.Reframe.Arrow.ext ?_ ?_
    · exact f.naturality φ x.val
    symm
    change Actor.map φ (d.changeFrame hl x)⁻¹ = (d.changeFrame _ _)⁻¹
    rw [map_inv]
    congr 1
    suffices ∀ h', Actor.map φ (d.changeFrame hl x) = Actor.gird
        (hl := hl) (d.actor (X.map φ x.val)) h' from this _
    rw [← d.map]
    exact fun _ => Actor.map_gird ..

lemma actor_shift (a : G.arr A) (x y : (X.onSet (d.den hl).nonvanishing).space A)
    (h : G.Edge a x.val y.val) :
    (d.changeFrame hl y)⁻¹ * (F.arr.app a).actor = (d.changeFrame hl x)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
  symm
  unfold changeFrame
  suffices ∀ h₁ h₂, (d.actor y.val).gird (hl := hl) h₁ =
      (F.arr.app a).actor * (d.actor x.val).gird (hl := hl) h₂ from this _ _
  rw [← h.src, ← h.tgt, d.act]
  intro _ _
  exact Actor.gird_mul _ _ _ (F.arr.app a).fits _

lemma moving (hc : F.Cart) : Nonempty (G.Moving (d.den hl).nonvanishing) := by
  let i := (X.onSet (d.den hl).nonvanishing).ι
  have h : d.shift hl ≫ (S.gd l).src = i ≫ f := rfl
  let m := hc.sq.lift _ _ h
  have h₁ {A} (x) : F.arr.app (m.app (A := A) x) = (d.shift hl).app x :=
    congrArg (fun z => Hom.app z x) (hc.sq.lift_fst _ _ h)
  have h₂ {A} (x) : G.src.app (m.app (A := A) x) = x.val :=
    congrArg (fun z => Hom.app z x) (hc.sq.lift_snd _ _ h)
  refine ⟨⟨m, h₂, ?_⟩⟩
  intro A x y a he
  have es : G.src.app a = G.src.app (m.app x) := he.src.trans (h₂ x).symm
  apply hc.sq.app_ext _ (by rw [G.src_comp,es])
  refine Reframe.Arrow.ext ?_ ?_
  · rw [F.comp]
    change (S.gd l).src.app (F.arr.app a) = (S.gd l).src.app _
    rw [F.src, F.src, es]
  · rw [F.comp]
    change (F.arr.app (m.app y)).actor * _ = _
    rw [h₁,h₁]
    exact d.actor_shift hl a x y he

end Loose

public lemma Dress.extracts (hl : 0 < l) (hc : F.Cart)
    (vertex : ∀ i v, Dress F (S.vertexLead i v))
    (aux : ∀ i j, Dress F (S.dstLead i (.inr j))) :
    G.Extracts := by
  intro x
  obtain ⟨d⟩ := exists_loose vertex aux
  obtain ⟨d,h⟩ := d.normalize x
  refine ⟨_,?_,d.cut hl,d.moving hl hc⟩
  rw [(d.den hl).point_mem_nonvanishing (ELine.one G).isLine.isBundle]
  refine ⟨LinearMap.id,?_⟩
  change (d.actor x).girdle hl ∉ _
  rw [h,Actor.girdle_one]
  exact fun e => one_ne_zero e

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
