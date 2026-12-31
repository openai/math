module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer
public import OAI.NumberTheory.Langlands.ActionA.Functor

/-! # Promoting supports along the coefficient inclusion -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {A C D : Ac} [Tensor A] {F : AF A C} {G : AF C D}
  {a b : A}

namespace ActionA.ModData

variable {S : ActionA C A} {T : ActionA D A} (z : (regular A).ModData S F)
  (m : S.ModData T G)

abbrev zipOn : (regular A).ModData T (F.seq G) :=
  (z.promote.seq m.promote).toModData

lemma zipOn_hom (x y) :
    ((z.zipOn m).zip x y).hom =
      (m.move (F x) y).hom ≫ₐ G.map (z.zip x y).hom := rfl

lemma zipOn_wr (f : Mor (F a) (F b)) (x) :
    (z.zipOn m).active.wr (G.map f) x = G.map (z.active.wr f x) := by
  apply ((z.zipOn m).zip a x).hom_isIso.cancel_left.mp
  rw [zip_right,zipOn_hom,zipOn_hom,raₐ% m.natural, Mor.seq_assoc,
    ← G.map_seq,← G.map_seq,z.zip_right]

lemma zipOn_wl (x) (f : Mor (F a) (F b)) :
    (z.zipOn m).active.wl x (G.map f) = G.map (z.active.wl x f) := by
  rw [Active.wl,zipOn_wr,Active.wl,G.map_seq,G.map_seq]
  rfl

end ActionA.ModData

variable {S : ActionA C A} {T : ActionA D A} {z : (ActionA.regular A).ModData S F}
  (m : S.ModData T G)

namespace Active.Vault

variable {R : Store} (V : z.active.Vault R)

def map : (z.zipOn m).active.Vault R where
  bank r :=
    { ok := fun f => ∃ g, V.holds r g ∧ G.map g = f
      map := fun f => ⟨_, (V.bank r).map f,rfl⟩
      seq := by
        rintro x y s g h ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
        exact ⟨_,(V.bank r).seq hg hh,G.map_seq ..⟩
      wl := by
        rintro x _ _ f ⟨g,hg,rfl⟩
        exact ⟨_,(V.bank r).wl x hg,(z.zipOn_wl m ..).symm⟩ }
  mono := by
    rintro r t h x y f ⟨g,hg,rfl⟩
    exact ⟨_,V.mono h g hg,rfl⟩
  tiny := by
    rintro r x y f ⟨g,hg,rfl⟩
    obtain ⟨t,c,d,e⟩ := V.tiny g hg
    exact ⟨t,c,d,_,e,rfl⟩
  commute := by
    rintro r t x y s u f g ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ h
    rw [Commute, z.zipOn_wr, z.zipOn_wr, z.zipOn_wl,z.zipOn_wl,← G.map_seq,← G.map_seq,
      (V.commute hf hg h).eq]

lemma map_holds {r} {f : Mor (F a) (F b)} (h : V.holds r f) :
    (V.map m).holds r (G.map f) := ⟨_,h,rfl⟩

lemma Deep.map {V : z.active.Vault R} {l} (h : V.Deep l) :
    (V.map m).Deep l where
  unit := h.unit
  bip := h.bip
  width := h.width
  iso k e := by
    obtain ⟨i,f,g⟩ := h.iso k e
    exact ⟨G.iso i,V.map_holds m f,V.map_holds m g⟩

end Active.Vault
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer

open scoped Ac

variable {I : Type} {U : UFrame I} {B : I → Bench}
  {A C D : Ac.{0}} [Tensor A] {F : AF A C}
  (R : Renderer U B F) (G : AF C D)

abbrev post : Renderer U B (F.seq G) :=
  ⟨R.via,fun f => G.map (R.showArr f)⟩

variable {G R} {S : ActionA C A} {T : ActionA D A}
  {z : (ActionA.regular A).ModData S F}
  (m : S.ModData T G)

lemma Genuine.post (h : R.Genuine z.active) :
    (R.post G).Genuine (z.zipOn m).active where
  same s := congrArg G.map (h.same s)
  passive f := congrArg G.map (h.passive f)
  seq f g := (congrArg G.map (h.seq f g)).trans (G.map_seq ..)
  right_sq f x := by
    change (z.zipOn m).active.wr (G.map _) _ ≫ₐ G.map (R.clasp _ _) =
      G.map (R.clasp _ _) ≫ₐ G.map _
    rw [z.zipOn_wr,← G.map_seq,← G.map_seq,h.right_sq]

lemma Clear.post {V : z.active.Vault (rooms U B)} {l} (h : R.Clear V l) :
    (R.post G).Clear (V.map m) l where
  toGenuine := h.toGenuine.post m
  deep := h.deep.map m
  rank_nn := h.rank_nn
  weight := h.weight
  holds c := V.map_holds m (h.holds c)
  lift := by
    rintro x y r k g ⟨g,c,rfl⟩
    obtain ⟨f,hf,rfl⟩ := h.lift k c
    exact ⟨f,hf,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer

namespace OAI.NumberTheory.Langlands.Stored

open scoped Ac

variable {A C : Ac} [Tensor A] {F : AF A C} {D : Active F} {R : Store}

/-- All arrows are welcome. -/
def mapVault (s : Stored R D) : D.Vault R where
  bank r := {
    ok := s.Supports r
    map := fun _ => s.supports_passive r _
    seq := fun h g => Supports.seq h g
    wl := fun _ _ _ _ h => h.wl _
  }
  mono h _ _ _ c := c.mono h
  tiny _ c := by
    obtain ⟨_,f,g,k⟩ := c.shrink
    exact ⟨_,g,f,k⟩
  commute h g := Supports.commute h g

end OAI.NumberTheory.Langlands.Stored

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread

open scoped Ac
open Filter

variable {I : Type} {U : UFrame I} {B : I → Bench}
  {A C : Ac.{0}} [Tensor A] {F : AF A C} {D : Active F}
  (R : Renderer U B F) (s : Stored (rooms U B) D)

abbrev Moves (B : I → Bench) := (i : I) → (B i).S.Move

def move {x y : thread U B} (m : Moves B) (f : Arr x y) : Arr x y :=
  fun i => (B i).s.move (m i) (f i)

namespace Renderer

/-- Criterion for clear rendering in the split rank case. -/
structure Gloss (rank : A → ℝ) : Prop extends R.Genuine D where
  moves {x y} (m : Moves B) (f : Arr x y) :
    R.showArr (move m f) = s.move (U.cls m) (R.showArr f)
  full {x y} (g : Mor (F (R.via x)) (F (R.via y))) :
    ∃ f : Arr x y, R.showArr f = g
  weight (x) : rank (R.via x) = wt x
  nn (a) : 0 ≤ rank a
  unit : rank (tUnit _) = 1
  bip (a b) : rank (bip a b) = rank a + rank b
  iso {a b} : rank a = rank b → Nonempty (IsoA (F a) (F b))

variable {R s}

lemma Gloss.clear {rank} (h : R.Gloss s rank) : R.Clear s.mapVault rank where
  toGenuine := h.toGenuine
  rank_nn := h.nn
  weight := h.weight
  deep := {
    unit := h.unit
    bip := h.bip
    width w hw := by
      obtain ⟨x,k⟩ := width U B w hw
      exact ⟨R.via x,(h.weight x).trans k⟩
    iso b e := by
      obtain ⟨i⟩ := h.iso e
      obtain ⟨j,p⟩ := s.exists_iso b i
      exact ⟨j,p,p.inv⟩ }
  holds := by
    intro x y r f k m n a
    obtain ⟨m,rfl⟩ := U.cls_surjective m
    obtain ⟨n,rfl⟩ := U.cls_surjective n
    rw [← h.moves, ← h.moves]
    exact h.same ((k.and ((U.store_agree ..).mp a)).mono fun _ i => i.1 i.2)
  lift := by
    intro x y r b g c
    obtain ⟨q,t,l,e⟩ := (show s.Supports (U.cls r) g from c).shrink
    obtain ⟨m,a,p,-⟩ := b.fresh t
    obtain ⟨m,rfl⟩ := U.cls_surjective m
    have k : U.cls (fun i => (B i).S.act (m i) ⊤) ≤ U.cls r :=
      p.trans (sup_le l le_rfl)
    obtain ⟨f,rfl⟩ := h.full g
    exact ⟨move m f, ((U.cls_le ..).mp k).mono fun i u => ((B i).s.supports_move _ _).mono u,
      (h.moves m f).trans (e.fix a)⟩

end Renderer
end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread
