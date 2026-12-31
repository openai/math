module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.GearCases
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Swap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.GearScale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dilation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Home passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Blend Arith Filter
open scoped Ac

open Slot

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}
  {D : Desk t} {T : ETape P L}

namespace Flow

section
variable [IsDense R] {m : Map R R} (hp : ∀ p, m.place (P.place p) = P.place p)
  (hm : m.Strong) (hT : T.Valid)
include hp hm hT

def move : Flow T (T.map m P) :=
  ofRoute (Gear.map_rigid hp hm) (Gear.map_slides hp) (Gear.mapRoute hp T) hT

omit [IsDense R] in
lemma valid_move : (T.map m P).Valid :=
  valid (Gear.map_rigid hp hm) (Gear.mapRoute hp T) hT one_pos

lemma move_joint (s : Recital D T) (p) (x : (D.wheel p).Single) (X w l h) :
    ((move hp hm hT).carry s).joint p x X w l h =
      (m.reduceHom (P.place p) (P.place p) l h _).push
        (m.c.sub (s.joint p x X w l h)) := by
  rw [joint]
  erw [(Gear.map hp).reduced_refl]
  rfl

end

section
variable [IsDense R] [NeutralTensor R] {K : R.Bundle}
  (hn : K.Neutral) (hk : 0 < K.rank) (hT : T.Valid)
include hn hk hT

def scale : Flow T (T.amplify K) :=
  ofRoute (Gear.amp_rigid P K hn hk) (Gear.amp_slides P K) (Gear.ampRoute K T) hT

omit [IsDense R] in
lemma valid_scale : (T.amplify K).Valid :=
  valid (Gear.amp_rigid P K hn hk) (Gear.ampRoute K T) hT hk

lemma scale_joint (s : Recital D T) (p) (x : (D.wheel p).Single) (X w l h) :
    ((scale hn hk hT).carry s).joint p x X w l h =
      (P.place p).rgt l h K (T.S X w) (s.joint p x X w l h) := by
  rw [joint]
  erw [(Gear.amp P K).reduced_refl]
  rfl

end
end Flow

private lemma tensor_from (K A B : R.Bundle)
    (f : Mor (K.tensor A).obj B.obj) :
    (K.tensorLeft.bundle A).map B f = (K.tensor A).map B f := by
  have h : (K.tensorLeft.bundle A).map (K.tensor A) (aid _) = aid _ :=
    congrArg IsoA.hom (K.cmp_tensorLeft A)
  erw [← Mor.aid_seq f, Bundle.map_seq _ (K.tensor A), h, Mor.aid_seq, Mor.aid_seq]

private lemma tensor_push (K A B C : R.Bundle) (f : Mor A.obj B.obj)
    (g : Mor (K.tensorLeft.bundle B).obj C.obj) (x : A.Cut) :
    ((K.tensor A).map C (K.tensorLeft.c.map f ≫ₐ g)).push (K.tensorLeft.g.sub x) =
      ((K.tensorLeft.bundle B).map C g).push
        (K.tensorLeft.g.sub ((A.map B f).push x)) := by
  rw [← tensor_from, Bundle.map_seq _ (K.tensorLeft.bundle B),
    AddMap.bundle_map, Mor.seq_push, K.tensorLeft.exactG.sub_push]

structure HomeLane (m : Map R R) (K : R.Bundle) (s : Recital D T) where
  over : Recital D (plus P m K T)
  laws : over.Laws
  widens : s.Widens over
  valid : (plus P m K T).Valid
  bridge (X : t.Frame L) (w : ℝ) (a : Mat) :
    IsoA ((plus P m K (T.array a)).S X w).obj (((plus P m K T).S X w).array a).obj
  col (X : t.Frame L) (w : ℝ) {a} (r : Mor Mat.one a) :
    K.obj ◁ₐ m.c.map ((T.S X w).objArrayMat r) ≫ₐ (bridge X w a).hom =
      ((plus P m K T).S X w).objArrayMat r
  glyph (X w) {a} (x : D.F.pred a) :
    over.glyph x X w =
      (((plus P m K (T.array a)).S X w).map (((plus P m K T).S X w).array a)
        (bridge X w a).hom).push
          (home P m K (T.array a) X w (s.glyph x X w))
  joint (p) (x : (D.wheel p).Single) (X w l h) :
    over.joint p x X w l h = spot P m K T X w p l h (s.joint p x X w l h)

theorem homeLane [IsDense R] [NeutralTensor R] {m : Map R R} {K : R.Bundle}
    (hp : ∀ p, m.place (P.place p) = P.place p) (hm : m.Strong)
    (hn : K.Neutral) (hk : 0 < K.rank) (hT : T.Valid) {s : Recital D T} (hs : s.Laws) :
    Nonempty (HomeLane m K s) := by
  let f := Flow.move hp hm hT
  have ht := Flow.valid_move hp hm hT
  let g := Flow.scale hn hk ht
  have hu := Flow.valid_scale hn hk ht
  refine ⟨{
    over := g.carry (f.carry s)
    laws := g.laws_here (f.laws_here hs hT ht) ht hu
    widens := Recital.Widens.trans (f.widens (s := s) hT) (g.widens ht)
    valid := hu
    bridge := fun X w a => (K.tensorLeft.c.iso (f.bridge X w a)).trans (g.bridge X w a)
    col := ?_
    glyph := ?_
    joint := ?_ }⟩
  · intro X w a r
    have c := f.bridge_col X w r
    have d := g.bridge_col X w r
    change _ = aid _ ≫ₐ _ at c d
    erw [Mor.aid_seq] at c d
    change K.tensorLeft.c.map _ ≫ₐ K.tensorLeft.c.map _ ≫ₐ _ = _
    erw [← Mor.seq_assoc, ← AF.map_seq]
    erw [c]
    exact d
  · intro X w a x
    rw [g.glyph, f.glyph]
    exact (tensor_push K (m.bundle ((T.S X w).array a)) (((T.map m P).S X w).array a)
      (((plus P m K T).S X w).array a) (f.bridge X w a).hom (g.bridge X w a).hom
      (m.g.sub (s.glyph x X w))).symm
  · intro p x X w l h
    rw [Flow.scale_joint, Flow.move_joint]
    rfl

namespace HomeLane
variable {m : Map R R} {K : R.Bundle} {s : Recital D T} (k : HomeLane m K s)

lemma bridge_one (X w) : (k.bridge X w Mat.one).hom = aid _ := by
  have h := k.col X w (aid _)
  change (tLeft K.obj).map _ ≫ₐ _ = _ at h
  erw [Bundle.objArrayMat, Bundle.objArrayMat, AF.map_aid, AF.map_aid, AF.map_aid,
    Mor.aid_seq, AF.map_aid] at h
  exact h

lemma single (X w) (x : D.F.Single) :
    k.over.glyph x X w = home P m K T X w (s.glyph x X w) := by
  erw [k.glyph, k.bridge_one, Bundle.map_aid, Mor.aid_push]
  rfl

end HomeLane

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Travel and the moved evaluation
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Blend Arith Filter
open scoped Ac

def iso_subVia {C D : Ac} [Abel C] [Abel D] {X : C} {Y : D} {F : AF C D} (h : F.Exact)
    (i : IsoA (F X) Y) (x : Sb X) : IsoA (F x.obj) (i.hom.push (F.sub x)).obj :=
  ((h.map_monic x.incl_monic).seq i.hom_monic).iso (Sb.incl_monic _) (by
    rw [Sb.range_incl, Mor.range_seq]
    rfl)

variable {R : Arith}

lemma iso_eval {v : R.Place} (e : v.Eval) {X Y : R.C} (i : IsoA X Y) :
    e.len X = e.len Y := by
  have aux {X Y} (hy : v.IsLocal Y) (f : Mor X Y) (hf : f.Monic) :
      e.len X ≤ e.len Y := by
    rw [e.len_exact hy ⟨hf, f.exact_range, Sb.proj_epic _⟩]
    exact le_add_of_nonneg_right (e.len_nonneg _)
  by_cases h : v.IsLocal Y
  · exact (aux h _ i.hom_monic).antisymm (aux (h.of_iso i) _ i.inv_monic)
  · exact (e.len_off (fun hx => h (hx.of_iso i.symm))).trans (e.len_off h).symm

variable {P : PrimePlaces R} {L : ℝ} {t : Terrain} {D : Desk t} {T U : ETape P L}

-- The joint cut seen as object.
def Ear (s : Recital D T) (p) (x : (D.wheel p).Single) (X w l h) :=
  (s.joint p x X w l h).obj

lemma ear_local (s : Recital D T) (p) (x : (D.wheel p).Single) (X w l h) :
    (P.place p).IsLocal (Ear s p x X w l h) :=
  ((P.place p).isLocal_reduce ..).of_monic (s.joint p x X w l h).incl_monic

def Flow.ear (f : Flow T U) (s : Recital D T) (p) (x : (D.wheel p).Single) (X w l h) :
    IsoA (f.gear.c (Ear s p x (f.gear.lens.frame X) (f.gear.lens.width w)
      (f.gear.lens.time l) (f.gear.lens.time h))) (Ear (f.carry s) p x X w l h) :=
  iso_subVia f.gear.exactC (f.gear.reduced p l h (f.bridge X w Mat.one))
    (s.joint p x (f.gear.lens.frame X) _ _ _)

section Move

variable [IsDense R] {m : Map R R} (hp : ∀ p, m.place (P.place p) = P.place p)
  (hm : m.Strong) (hT : T.Valid) (s : Recital D T)

def Recital.moved : Recital D (T.map m P) :=
  (Flow.move hp hm hT).carry s

lemma Recital.widens_moved : s.Widens (s.moved hp hm hT) :=
  (Flow.move hp hm hT).widens hT

lemma Recital.Laws.moved {s : Recital D T} (hs : s.Laws) : (s.moved hp hm hT).Laws :=
  (Flow.move hp hm hT).laws_here hs hT (Flow.valid_move hp hm hT)

def ear_moved (p) (x : (D.wheel p).Single) (X w l h) :
    IsoA (m.c (Ear s p x X w l h)) (Ear (s.moved hp hm hT) p x X w l h) :=
  (Flow.move hp hm hT).ear s p x X w l h

variable {s}

lemma HomeLane.eval {K : R.Bundle} (k : HomeLane m K s)
    (p) (x : (D.wheel p).Single) (e : (P.place p).Eval) (X w l h) :
    e.len (Ear k.over p x X w l h) = K.rank * e.len (Ear (s.moved hp hm hT) p x X w l h) := by
  rw [← e.len_tensor K (ear_local _ _ _ _ _ _ _)]
  unfold Ear
  rw [k.joint, Recital.moved, Flow.move_joint]
  symm
  exact iso_eval e (iso_subVia K.tensorLeft.exactC
    (tAssoc K.obj (m.c (T.S X w).obj) ((P.place p).window l h)).symm
    ((m.reduceHom (P.place p) (P.place p) l h _).push (m.c.sub (s.joint p x X w l h))))

end Move

def sunset (d : ℝ) (X : t.Frame L) : t.Frame L := (Lens.travel d).frame X

structure Trip (s : Recital D T) (d : ℝ) where
  tape : ETape P L
  run : Recital D tape
  valid : tape.Valid
  mass : tape.mult = T.mult
  laws : run.Laws
  widens : s.Widens run
  K : R.Bundle
  rank : K.rank = Real.exp d
  wire (p) (x : (D.wheel p).Single) (X l h) :
    IsoA (K.obj ⊗ₒ Ear s p x (sunset d X) ((Lens.travel d).width 0) l h)
      (Ear run p x X 0 l h)

variable [IsDense R] {m : Map R R} {s : Recital D T}

lemma Trip.eval (hp : ∀ p, m.place (P.place p) = P.place p) (hm : m.Strong) (hT : T.Valid)
    {d : ℝ} (t : Trip s d)
    (p) (x : (D.wheel p).Single) (e : (P.place p).Eval) (X l h) :
    e.len (Ear (t.run.moved hp hm t.valid) p x X 0 l h) =
      Real.exp d * e.len (Ear (s.moved hp hm hT) p x (sunset d X) 0 l h) := by
  have z : 0 = (Lens.travel d).width 0 := (mul_zero _).symm
  have r : (m.bundle t.K).rank = Real.exp d := (m.rank_eq _).trans t.rank
  conv_rhs => rw [z, ← r, ← e.len_tensor _ (ear_local _ _ _ _ _ _ _)]
  exact (iso_eval e (((tLeft _).iso (ear_moved hp hm hT s p x (sunset d X)
      ((Lens.travel d).width 0) l h)).symm.trans <|
    (m.tc.mul _ _).trans <|
      (m.c.iso (t.wire p x X l h)).trans (ear_moved hp hm t.valid t.run p x X 0 l h))).symm

theorem trip [NeutralTensor R] (hs : s.Laws) (hT : T.Valid) (d : ℝ) {K : R.Bundle}
    (hn : K.Neutral) (rk : K.rank = Real.exp d) : Nonempty (Trip s d) := by
  let a := Gear.travel P d
  obtain ⟨U, mu, ⟨e⟩⟩ := a.loom.can_route (fun _ => T)
    (a.loom.mix.const _) (fun _ _ => a.can _) (fun _ _ => a.can _)
  have rr : a.Rigid := Gear.travel_rigid _ _
  let f := Flow.ofRoute rr (Gear.travel_slides _ _) e hT
  have hu := Flow.valid rr e hT one_pos
  have pos : 0 < K.rank := rk.symm ▸ Real.exp_pos d
  let g := Flow.scale hn pos hu
  have hv := Flow.valid_scale hn pos hu
  exact ⟨{
    tape := _
    run := g.carry (f.carry s)
    valid := hv
    mass := by
      change K.rank * U.mult = T.mult
      change U.mult = 1 * (T.mult * Real.exp (-d)) at mu
      rw [mu, one_mul, rk, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    laws := g.laws_here (f.laws_here hs hT hu) hu hv
    widens := Recital.Widens.trans (f.widens (s := s) hT) (g.widens hu)
    K := K
    rank := rk
    wire := fun p x X l h => ((tLeft K.obj).iso (f.ear s p x X 0 l h)).trans
      (g.ear (f.carry s) p x X 0 l h) }⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
