module

public import OAI.NumberTheory.Langlands.Dock
public import OAI.NumberTheory.Langlands.AG.Blend
public import OAI.NumberTheory.Langlands.LatticeModifications.Speck

/-! ## Reducing the stamp comparison to page bases and readout on perfect points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open _root_.CategoryTheory
open AG Space EQC uGear

variable {R : Roster} {S : Shape R} {r : S.Rattle}
    {i : R.I} {a : TipData R.n R.E}
    (h : (r.tip i).info = some a)
    {l l' m s : ℕ∞}
    (k : S.Fits m l) (k' : r.dst.Fits m l')
    (hs : S.throttle m = s) (hs' : r.dst.throttle m = s)

include h hs in
theorem roomLeft : uAtlas.Room (a.pre ++ ([a.x,a.y] ++ a.post)) m s :=
  S.voyageRoom i ((r.tip i).src h) hs

include h hs' in
theorem roomRight : uAtlas.Room (a.pre ++ ([a.y,a.x] ++ a.post)) m s :=
  r.dst.voyageRoom i ((r.tip i).tgt h) hs'

local notation "hw" => Profile.Tip.src (r.tip i) h
local notation "hw'" => Profile.Tip.tgt (r.tip i) h
local notation "ra" => roomLeft h hs
local notation "rb" => roomRight h hs'
local notation "bloc" => equivariant_fst R.p R.k R.σ ra rb
local notation "bloc'" => equivariant_snd R.p R.k R.σ ra rb
local notation "sprig" => S.voyageMap k i hw hs
local notation "sprig'" => r.dst.voyageMap k' i hw' hs'
local notation "sheet" => page R.p R.k R.σ ra rb k.pos

local notation "wheelhouse" => uGear R.p R.k R.σ a.pre [a.x,a.y] [a.y,a.x] a.post m

lemma fits_rawPos (k : S.Fits m l) : 1 ≤ l := by
  simpa using Order.succ_le_of_lt k.right_pos

abbrev dipLeft (one : 1 ≤ l) :=
  (S.tinct i ((r.tip i).snd h) a.y.factor a.y.down).pull (S.forgetMap one)

abbrev dipRight (one : 1 ≤ l') :=
  (r.dst.tinct i ((r.tip i).symm.fst ((r.tip i).symm_some h)) a.y.factor a.y.down).pull
    (r.dst.forgetMap one)

structure Balm where
  old : Blend sprig (bloc).map (dipLeft h (fits_rawPos k)) (sheet false)
  new : Blend sprig' (bloc').map (dipRight h (fits_rawPos k')) (sheet true)
  notes {A : R.Alg} [PerfectRing A R.p] {x : S.atlas ⊤ A} {y : r.dst.atlas ⊤ A}
      (j : r.Joins 0 x y)
      (z : wheelhouse A)
      (p : (S.voyage k i hw).app ((S.forget le_top).app x) = (uGear.fst ..).app z)
      (q : (r.dst.voyage k' i hw').app ((r.dst.forget le_top).app y) = (uGear.snd ..).app z) :
    Smear R.p R.k R.σ ra rb k.pos z
      (old.sec.eval ⟨(_,z),p⟩)
      (new.sec.eval ⟨(_,z),q⟩)
      (r.acrylic h ((S.forget le_top).app x) ((r.dst.forget le_top).app y))

private lemma pb_nat {k : Type} [CommRing k] {X Y Z : Space k}
    {p : X ⟶ Z} {q : Y ⟶ Z} {M : QC Y}
    (s : ((QC.pull (pb.snd p q)).obj M).Sec)
    {A B} (φ : A ⟶ B) (x : X A) (y : Y A) (h h') :
    M.map φ rfl (s.eval ⟨(x,y),h⟩) = s.eval ⟨(X.map φ x, Y.map φ y),h'⟩ :=
  s.naturality φ rfl

variable {h k k' hs hs'} (g : Balm h k k' hs hs')

private lemma Balm.spread {A}
    (x : S.atlas l A) (y : r.dst.atlas l' A) (z : wheelhouse A)
    (p : (S.voyage k i hw).app x = (uGear.fst ..).app z)
    (q : (r.dst.voyage k' i hw').app y = (uGear.snd ..).app z)
    {X : S.atlas ⊤ (AG.core R.p A)}
    {Y : r.dst.atlas ⊤ (AG.core R.p A)}
    (j : r.Joins 0 X Y)
    (hx : (S.atlas l).map (AG.core.proj R.p A) ((S.forget le_top).app X) = x)
    (hy : (r.dst.atlas l').map (AG.core.proj R.p A) ((r.dst.forget le_top).app Y) = y) :
    Smear R.p R.k R.σ ra rb k.pos z
      (g.old.sec.eval ⟨(_,z),p⟩)
      (g.new.sec.eval ⟨(_,z),q⟩)
      (r.acrylic h ((S.forget (fits_rawPos k)).app x) ((r.dst.forget (fits_rawPos k')).app y)) := by
  subst x y
  obtain ⟨Z,hz,hz'⟩ := j.gearFill k k' h
  have ez : (wheelhouse).map (AG.core.proj R.p A) Z = z := by
    apply uGear.ext
    · rw [←p,Hom.naturality,Hom.naturality,hz]; rfl
    · rw [←q,Hom.naturality,Hom.naturality,hz']; rfl
  subst z
  have t := (g.notes j Z hz.symm hz'.symm).map (AG.core.proj R.p A) rfl
  rw [←pb_nat g.old.sec _ _ _ hz.symm p,←pb_nat g.new.sec _ _ _ hz'.symm q]
  rw [Hom.naturality, Hom.naturality,forget_forget,forget_forget, ←acrylic_natural]
  exact t

variable {X : Space R.k} {G : GD X} {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
    {F : G.Map (S.gd l) f} {F' : G.Map (r.dst.gd l') f'} {e : EStamp G}

include g in
private lemma Balm.seal (t : r.Paint h F F' e)
    {z} (Z : G.Map (bottleGD R.p R.k R.σ ra rb) z)
    (p : f ≫ S.voyage k i hw = z ≫ uGear.fst ..)
    (b : F.arr ≫ (sprig).arr = Z.arr ≫ (bloc).map.arr)
    (q : f' ≫ r.dst.voyage k' i hw' = z ≫ uGear.snd ..)
    (d : F'.arr ≫ (sprig').arr = Z.arr ≫ (bloc').map.arr) :
    ((sepia R.p R.k R.σ ra rb k.pos a.ry).pull Z).Same e := by
  refine EStamp.Color.same ?_ t.color
  refine color_smear a.ry (g.old.pigment F Z p b) (g.new.pigment F' Z q d) (fun x => ?_)
  obtain ⟨_,_,hx,hy,j⟩ := t.swatch x
  exact g.spread _ _ (z.app x) (congrArg (·.app x) p) (congrArg (·.app x) q) j hx hy

lemma Paint.oil (t : r.Paint h F F' e)
    (fill : ∀ {m s} (k : S.Fits m l) (k' : r.dst.Fits m l')
      (hs : S.throttle m = s) (hs' : r.dst.throttle m = s), Nonempty (Balm h k k' hs hs')) :
    r.Payload h F F' e where
  aux := t.accents
  gear k k' hs hs' := by
    obtain ⟨z,Z,p,b,q,d⟩ := t.shade k k' hs hs'
    obtain ⟨g⟩ := fill k k' hs hs'
    exact ⟨z,Z,p,b,q,d,g.seal t Z p.symm b.symm q.symm d.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
