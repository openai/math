module

public import OAI.NumberTheory.Langlands.Low.Door.Wash
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension
import OAI.NumberTheory.Langlands.Cloud.SpreeSeq
import OAI.NumberTheory.Langlands.SpreeWhisk

/-!
# Active expression for rectangles

A column acts on the left cylinder on the second input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands

open scoped Ac

variable {A B : Cloud} {d : ℝ} {Z X Y : A.N}

def mulRight (T : TFun A.N B.N) (Y) :
    AI (T.toAF.seq (tRight (T Y))) ((tRight Y).seq T.toAF) where
  app X := T.mul X Y
  natural f := by simpa using! T.mul_nat f (aid Y)

def path (f : Mor (A.W.eval d Z) (A.W.eval d X)) (Y) :=
  (A.W.eval d).map (tBraid Y Z).hom ≫ₐ (A.R.activeAt d).wr f Y

variable [Wires.ExtensionKit.{0,0}]

def shape (f : Mor (A.W.eval d Z) (A.W.eval d X)) (q : Sb (A.W.eval d Y)) :=
  (path f Y).push (A.R.cyl Z q)

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] {F : TFun A.N (FB C)}

lemma Pair.shape [A.Central] {L : Door A F} {hd : 0 < d} {u v a b}
    {f : Mor (A.W.eval d Z) (A.W.eval d X)}
    (h : L.Pair hd u a) (k : L.Pair hd (X := Y) v b) (hf : f.range = a) :
    L.Pair hd ((gadget F hd).rectangle u v) (shape f b) := by
  rw [Door.shape,path,Mor.seq_push]
  exact h.rectangle k hf
variable {T : TFun A.N B.N} {s : A.Spree B T.toAF}

lemma shape_link (w : ∀ Y, s.Whisk Y (T Y) (fun X => T.mul X Y))
    {f : Mor (A.W.eval d Z) (A.W.eval d X)} {g} (h : s.Rel d f g)
    (q : Sb (A.W.eval d Y)) :
    ∃ r, s.Rel d (path f Y) r ∧
      ((B.W.eval d).map (T.mul X Y).hom).push (shape g (s.sp q)) =
        r.push (s.sp (A.R.cyl Z q)) := by
  refine ⟨_,(s.rel_map d (tBraid Y Z).hom).seq
    (h.wr (e := mulRight T Y) (w Y)),?_⟩
  rw [w Z, ← Mor.seq_push, ← Mor.seq_assoc, ← AF.map_seq, T.braid,
    AF.map_seq, Mor.seq_assoc, shape, path]
  change _ = Mor.push (_ ≫ₐ _ ≫ₐ (B.W.eval d).map (T.mul Z Y).inv ≫ₐ _ ≫ₐ _) _
  rw [← Mor.seq_assoc ((B.W.eval d).map (T.mul Z Y).hom), ← AF.map_seq]
  simp [Mor.seq_push]
  rfl
lemma shape_le (w : ∀ Y, s.Whisk Y (T Y) (fun X => T.mul X Y))
    {f : Mor (A.W.eval d Z) (A.W.eval d X)} {g} (h : s.Rel d f g)
    (q : Sb (A.W.eval d Y)) :
    ((B.W.eval d).map (T.mul X Y).hom).push (shape g (s.sp q)) ≤ s.sp (shape f q) := by
  obtain ⟨r,hr,e⟩ := shape_link w h q
  exact e.trans_le (hr.push_le _)

lemma sub_shape (e : A.Emb B)
    (f : Mor (A.W.eval d Z) (A.W.eval d X)) (q : Sb (A.W.eval d Y)) :
    e.sub (shape f q) =
      ((B.W.eval d).map (e.F.mul X Y).hom).push (shape (e.arr f) (e.sub q)) := by
  obtain ⟨r,hr,h⟩ := shape_link e.spree_whisk (e.rel_arr f) q
  rw [shape,e.sub_push,(e.rel_arr _).unique hr]
  exact h.symm

variable [A.Central] [B.Central]
  {C' : Ac.{0}} [Abel C'] [TauDepth C'] [Measured C'] [LocalCore C'] [SemTensor C']
  [TailTensor C'] [Subsingleton (Eval C')] {G : TFun B.N (FB C')}

lemma Wash.rectangle_le {L : Door A F} {K : Door B G} (W : Wash L K T)
    {hd : 0 < d} {u : Sb (win d (F X))} {v : Sb (win d (F Y))}
    (hu : L.On hd u) (hv : L.On hd v) :
    ((eval G d).map (T.mul X Y).hom).push
      ((gadget G hd).rectangle (W.wash hd u) (W.wash hd v)) ≤
        W.wash hd ((gadget F hd).rectangle u v) := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := hv
  obtain ⟨f,hf,g,h,hg⟩ := W.cover p
  rw [hf] at hg
  exact ((K.push _ ((W.pair hp).shape (W.pair hq) hg)).le
    (W.pair (hp.shape hq hf))).mp (shape_le W.whisk h q)

end OAI.NumberTheory.Langlands.Low.Door
