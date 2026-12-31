module

public import OAI.NumberTheory.Langlands.WordLens
public import OAI.NumberTheory.Langlands.ArrayLensFocus
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Absorbing the first k slots into the auxiliary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

open ArrayLens Score Function

variable {a b c d L n m : ℕ}

def addEmb (e : Fin a ↪ Fin c) (f : Fin b ↪ Fin d) : Fin (a+b) ↪ Fin (c+d) :=
  (finSumFinEquiv.symm.toEmbedding.trans (e.sumMap f)).trans finSumFinEquiv.toEmbedding

variable (e : Fin a ↪ Fin c) (f : Fin b ↪ Fin d)

@[simp] theorem addEmb_left (i : Fin a) :
    addEmb e f (i.castAdd b) = (e i).castAdd d := by simp [addEmb]

@[simp] theorem addEmb_right (i : Fin b) :
    addEmb e f (i.natAdd a) = (f i).natAdd c := by simp [addEmb]

theorem castAdd_addEmb :
    (Fin.castAddEmb b).trans (addEmb e f) = e.trans (Fin.castAddEmb d) :=
  DFunLike.ext _ _ (addEmb_left e f)

theorem natAdd_addEmb :
    (Fin.natAddEmb a).trans (addEmb e f) = f.trans (Fin.natAddEmb c) :=
  DFunLike.ext _ _ (addEmb_right e f)

/-- First put the first block; then the second. -/
private theorem put_via (p : ArrayLens (Words L (a+b)) (Words L n)) (x y) :
    p.put x y =
    ((places (Fin.natAddEmb a)).trans p).put
      (((places (Fin.castAddEmb b)).trans p).put x (wordsAdd L a b y).1)
      (wordsAdd L a b y).2 := by
  rw [trans_put, trans_put, put_put, get_put, places_natAdd, places_castAdd,
    put_split, put_split]
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  simp only [Equiv.prodComm_apply, Equiv.prodComm_symm, Prod.swap_prod_mk,
    Prod.mk.eta, Equiv.symm_apply_apply]

theorem put_addEmb (x : Words L (c+d)) (y) :
    wordsAdd L c d ((places (addEmb e f)).put x y) =
    ((places e).put (wordsAdd L c d x).1 (wordsAdd L a b y).1,
     (places f).put (wordsAdd L c d x).2 (wordsAdd L a b y).2) := by
  rw [put_via]
  unfold places
  rw [← slots_trans, ← slots_trans, castAdd_addEmb, natAdd_addEmb, slots_trans, slots_trans]
  simp only [← places.eq_1]
  rw [places_castAdd, places_natAdd]
  simp only [trans_put, put_split, get_split, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Equiv.apply_symm_apply,
    Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
    (k : ℕ)

def absorb (F : WordScore L (k+n) E) : WordScore L n (copies (Words L k) E) :=
  F.group ((wordsAdd L k n).trans (Equiv.prodComm ..))

variable (F : WordScore L (k+n) E)

@[simp] theorem nd2_absorb (G) :
    (absorb k F).nd2 (absorb k G) = F.nd2 G :=
  nd2_group ..

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem nd1_absorb (G) :
    (absorb k F).nd1 (absorb k G) = F.nd1 G := by
  simp [absorb, group]

theorem absorb_front (G : WordScore L k E) (n) :
    absorb k (place (Fin.castAddEmb n) G) = G.diag _ := by
  rw [place, places_castAdd, flag_split, absorb, group_tile]

theorem place_absorb (e : Fin n ↪ Fin m) :
    place e (absorb k F) = absorb k (place (addEmb (.refl _) e) F) := by
  refine ext_array₂ fun t z => ?_
  simp only [absorb, place, mem_flag, ge_group, Sb.mem_group, Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, put_addEmb]
  simp only [places, slots_refl, whole_put]
  constructor
  · exact fun h j => h _
  · intro h j
    simpa only [Equiv.apply_symm_apply] using h ((wordsAdd L k m).symm (default, j))

theorem SymmetricWord.absorb (h : SymmetricWord F) :
    SymmetricWord (Separation.absorb k F) := by
  intro p
  rw [place_absorb]
  congr 1
  obtain ⟨q,hq⟩ := exists_shuffle (.refl _) (addEmb (.refl (Fin k)) p.toEmbedding)
  rw [← hq]
  exact h q

theorem moved2_absorb [QLinear C] (g : Gate L n) :
    (absorb k F).moved2 g =
      F.moved2 ((places (Fin.natAddEmb k)).mat g) := by
  rw [absorb, moved2_group, places_natAdd]
  rfl

end OAI.NumberTheory.Langlands.Separation
