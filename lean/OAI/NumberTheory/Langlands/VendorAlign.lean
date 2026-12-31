module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Spine.Wind
public import OAI.NumberTheory.Langlands.WireSys.Pull
import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Wind on global wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace WireSys

variable {C D E : Ac.{0}} [Tensor C] [Tensor D] [Tensor E] {I : Type} {U : UFrame I}

variable (R : WireSys E) {F : TFun C D} {G : TFun D E} {H : TFun C E}

lemma isoTI_cyl {J : TFun C E} (a : TI H J)
    {X} (Y) (p : R.pred (H X)) :
    R.map (a.app _).hom ((R.pull H).ten.cyl Y p) =
      (R.pull J).ten.cyl Y (R.map (a.app _).hom p) := by
  have s : (a.app X).hom ⊗ₐ (a.app Y).hom =
      (aid _ ⊗ₐ (a.app Y).hom) ≫ₐ ((a.app X).hom ⊗ₐ aid _) := (wl_seq_wr ..).symm
  rw [pull_cyl, pull_cyl, ← R.map_seq, a.mul, s, R.map_seq, R.map_seq,
    R.ten.cyl_iso, R.ten.cyl_map]

lemma double_cyl {X} (Y) (p : R.pred (G (F X))) :
    ((R.pull G).pull F).ten.cyl Y p = (R.pull (F.seq G)).ten.cyl Y p := by
  rw [pull_cyl, pull_cyl, pull_cyl]
  exact (R.map_seq ..).symm

def embTI (a : TI (F.seq G) H) : (R.pull H).Emb ((R.pull G).pull F) where
  app {X} p := R.pre (a.app X).hom p
  app_top := R.pre_top _
  app_bot := R.pre_hom_bot _
  app_sup := R.pre_hom_sup _
  app_inf := R.pre_inf _
  app_map {X Y} f p := by
    change R.pre _ (R.map (H.map f) p) = R.map ((F.seq G).map f) (R.pre _ p)
    rw [← R.map_inv, ← R.map_inv, ← R.map_seq, ← R.map_seq, a.inv_natural]
  app_pre {X Y} f p := by
    change R.pre _ (R.pre (H.map f) p) = R.pre ((F.seq G).map f) (R.pre _ p)
    rw [← R.pre_seq, ← R.pre_seq, a.natural]
  app_cyl Y X p := by
    change R.pre _ _ = ((R.pull G).pull F).ten.cyl _ (R.pre _ p)
    rw [double_cyl, ← R.map_inv, ← R.map_inv]
    exact R.isoTI_cyl a.symm Y p
  rk_app _ := by exact R.len.pre_iso_hom ..

theorem ontoTI (a : TI (F.seq G) H) (X) :
    Function.Surjective (R.embTI a |>.app (X := X)) :=
  fun p => ⟨R.pre (a.app X).inv p, R.pre_hom_inv ..⟩

namespace Junction
variable {S : WireSys D} {T : I → WireSys D}

def pullWire (j : S.Junction T) (F : TFun C D) :
    (S.pull F).Junction (fun i => (T i).pull F) where
  rel p q := j.rel p q

theorem Valid.pullWire {j : S.Junction T} (h : j.Valid U) (F : TFun C D) :
    (j.pullWire F).Valid U where
  lifts p := h.lifts p
  top := h.top
  bot := h.bot
  sup g k := h.sup g k
  inf g k := h.inf g k
  map f := h.map (F.map f)
  pre f := h.pre (F.map f)
  cyl Y X _ _ g := h.map (F.mul X Y).hom (h.cyl (F Y) g)
  rank g := h.rank g
  close g := h.close g

variable {S' : WireSys D} {T' : I → WireSys D}

def trimWire (j : S.Junction T) (l : S'.Emb S) (r : ∀ i, (T' i).Emb (T i)) :
    S'.Junction T' where
  rel p q := j.rel (l p) (fun i => r i (q i))

theorem Valid.trimWire {j : S.Junction T} (h : j.Valid U)
    (l : S'.Emb S) (r : ∀ i, (T' i).Emb (T i))
    (hr : ∀ i X, Function.Surjective ((r i).app (X := X))) :
    (j.trimWire l r).Valid U where
  lifts p := by
    obtain ⟨x,hx⟩ := h.lifts (l p)
    choose y hy using fun i => hr i _ (x i)
    exact ⟨y, h.congr hx (.of_forall fun i => (hy i).symm)⟩
  top := by simp [Junction.trimWire]; exact h.top
  bot := by simp [Junction.trimWire]; exact h.bot
  sup g k := by simp [Junction.trimWire]; exact h.sup g k
  inf g k := by simp [Junction.trimWire]; exact h.inf g k
  map f _ _ g := by simp [Junction.trimWire]; exact h.map f g
  pre f _ _ g := by simp [Junction.trimWire]; exact h.pre f g
  cyl Y _ _ _ g := by simp [Junction.trimWire]; exact h.cyl Y g
  rank g := by
    dsimp [Junction.trimWire] at g
    simpa using h.rank g
  close g e := h.close g (by simpa)

end Junction
end WireSys

namespace LatticeModifications.Costume
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {s : x.Spine} {v : x.View}
  {I : Type} {T : Theme I} {y : Costume.Yearly E T}
  {t : ∀ i, (y i).Spine} {w : ∀ i, (y i).View}
  (h : s.Wind v t w) (U : UFrame I)

abbrev focus (x : Costume E S) (v : x.View) := (x.a.port v).pull x.wire

namespace Spine.Wind

def junction : (x.focus v).sys.Junction (fun i => ((y i).focus (w i)).sys) where
  rel := h.Tracks _

variable {h U}

theorem Valid.junction (g : h.Valid U) : h.junction.Valid U :=
  (g.pullWire s.core).trimWire
    ((x.a.port v).sys.embTI s.through)
    (fun i => ((y i).a.port (w i)).sys.embTI (h.align i))
    (fun i => ((y i).a.port (w i)).sys.ontoTI (h.align i))

end Spine.Wind
end LatticeModifications.Costume
end OAI.NumberTheory.Langlands
