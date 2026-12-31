module

public import OAI.NumberTheory.Langlands.Separation.Normal
public import OAI.NumberTheory.Langlands.ArrayLensFlag
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Moving collections of slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArrayLens

open Function

variable {I J K : Type*} (X : Type*)

def slots (e : I ↪ J) : ArrayLens (I → X) (J → X) where
  get x i := x (e i)
  put x y := extend e y x
  get_put x y := funext fun i => e.injective.extend_apply ..
  put_get x := by
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      exact e.injective.extend_apply ..
    · exact extend_apply' _ _ _ h
  put_put x y z := by
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      simp only [e.injective.extend_apply]
    · simp only [extend_apply' _ _ _ h]

variable {X}

@[simp] theorem slots_get (e : I ↪ J) (x : J → X) (i) :
    (slots X e).get x i = x (e i) := rfl

@[simp] theorem slots_put (e : I ↪ J) (x : J → X) (y i) :
    (slots X e).put x y (e i) = y i :=
  e.injective.extend_apply ..

theorem slots_out (e : I ↪ J) (x : J → X) (y) {j} (h : j ∉ Set.range e) :
    (slots X e).put x y j = x j :=
  extend_apply' _ _ _ h

variable (X)

@[simp] theorem slots_refl :
    slots X (Embedding.refl I) = whole _ := by
  ext x y i
  exact slots_put (Embedding.refl I) x y i

theorem slots_equiv (e : I ≃ J) :
    slots X e.toEmbedding = ofEquiv (e.arrowCongr (.refl X)) := by
  ext x y j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact (slots_put e.toEmbedding x y i).trans
    (congrArg y (e.symm_apply_apply i).symm)

theorem slots_trans (e : I ↪ J) (f : J ↪ K) :
    slots X (e.trans f) = (slots X e).trans (slots X f) := by
  ext x y k
  rw [trans_put]
  by_cases h : k ∈ Set.range (e.trans f)
  · obtain ⟨i,rfl⟩ := h
    rw [slots_put, Embedding.trans_apply, slots_put, slots_put]
  rw [slots_out _ _ _ h]
  by_cases hx : k ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hx
    have : j ∉ Set.range e := by rintro ⟨i,rfl⟩; exact h ⟨i,rfl⟩
    rw [slots_put, slots_out _ _ _ this, slots_get]
  · rw [slots_out _ _ _ hx]

end ArrayLens

namespace Separation

open ArrayLens Score

variable {L n m k : ℕ}

abbrev places (e : Fin n ↪ Fin m) : ArrayLens (Words L n) (Words L m) :=
  slots (Bits L) e

theorem castAdd_ne (i : Fin n) (j : Fin m) :
    i.castAdd m ≠ j.natAdd n := by
  intro h
  have hh : (i:ℕ) = n + j.val := congrArg Fin.val h
  omega

theorem places_castAdd (L n m : ℕ) :
    places (Fin.castAddEmb m) =
      split ((wordsAdd L n m).trans (Equiv.prodComm ..)) := by
  refine ArrayLens.ext fun x y => funext fun i => ?_
  simp
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact slots_put (Fin.castAddEmb m) x y i
  | right i =>
    rw [Fin.append_right]
    exact slots_out _ x y (by rintro ⟨j,h⟩; exact castAdd_ne j i h)

theorem places_natAdd (L n m : ℕ) :
    places (Fin.natAddEmb n) = split (wordsAdd L n m) := by
  refine ArrayLens.ext fun x y => funext fun i => ?_
  simp
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact slots_out _ x y (by rintro ⟨j,h⟩; exact castAdd_ne i j h.symm)
  | right i =>
    rw [Fin.append_right]
    exact slots_put (Fin.natAddEmb n) x y i

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}

def place (e : Fin n ↪ Fin m) (F : WordScore L n E) : WordScore L m E :=
  (places e).flag F

variable (F : WordScore L n E) (e : Fin n ↪ Fin m)

@[simp] theorem place_refl :
    place (.refl _) F = F := by simp [place, places]

theorem place_trans (f : Fin m ↪ Fin k) :
    place (e.trans f) F = place f (place e F) := by
  simp only [place, places, slots_trans, flag_trans]

theorem front_eq (F : WordFamily L E) (n m) :
    front F n m = place (Fin.castAddEmb m) (F n) := by
  rw [place, places_castAdd, flag_split]
  rfl

theorem back_eq (F : WordFamily L E) (n m) :
    back F n m = place (Fin.natAddEmb n) (F m) := by
  rw [place, places_natAdd, flag_split]
  rfl

theorem bounded_place {F : WordScore L n E} (hf : F.Bounded) : (place e F).Bounded := hf.flag _

theorem l2_place {F : WordScore L n E} (hf : F.L2) : (place e F).L2 := hf.flag _

theorem place_add (G) : place e (F + G) = place e F + place e G :=
  flag_add ..

theorem place_scale (a : ℝ) : place e (F.scale a) = (place e F).scale a :=
  flag_scale ..

@[simp] theorem nd2_place (G) : (place e F).nd2 (place e G) = F.nd2 G :=
  nd2_flag ..

/-- Permuting the slots. -/
def shuffles (L n : ℕ) : Equiv.Perm (Fin n) →* Gate L n where
  toFun p := MatIso.ofEquiv (p.arrowCongr (.refl _))
  map_one' := MatIso.ofEquiv_refl
  map_mul' p q := by
    rw [MatIso.mul_def, ← MatIso.ofEquiv_trans]
    rfl

theorem shuffles_act [QLinear C] (p : Equiv.Perm (Fin n)) :
    (shuffles L n p).act F = place p.toEmbedding F := by
  rw [place, places, slots_equiv, flag_ofEquiv]
  exact MatIso.ofEquiv_act ..

def SymmetricWord : Prop :=
  ∀ p : Equiv.Perm (Fin n), place p.toEmbedding F = F

theorem exists_shuffle (f : Fin n ↪ Fin m) :
    ∃ p : Equiv.Perm (Fin m), e.trans p.toEmbedding = f := by
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair _ _ e.injective f.injective
  exact ⟨p, DFunLike.ext _ _ hp⟩

theorem SymmetricWord.nd2 {G : WordScore L m E}
    (hg : SymmetricWord G) (f : Fin n ↪ Fin m) :
    G.nd2 (place e F) = G.nd2 (place f F) := by
  obtain ⟨p,rfl⟩ := exists_shuffle e f
  rw [← nd2_place G p.toEmbedding, hg p, place_trans]

@[simp] theorem nlaw_place :
    (place e F).nlaw = F.nlaw :=
  (Sb.tileHom E (places e).cut).nlaw_mapScore (by simp) ..

@[simp] theorem nmean_place :
    (place e F).nmean = F.nmean :=
  (Sb.tileHom E (places e).cut).nmean_mapScore (by simp) ..

@[simp] theorem npairLaw_place (G) :
    (place e F).npairLaw (place e G) = F.npairLaw G :=
  (Sb.tileHom E (places e).cut).npairLaw_mapScore (by simp) ..

@[simp] theorem npair_place (G) :
    (place e F).npair (place e G) = F.npair G :=
  (Sb.tileHom E (places e).cut).npair_mapScore (by simp) ..

@[simp] theorem nd1_place (G) :
    (place e F).nd1 (place e G) = F.nd1 G :=
  (Sb.tileHom E (places e).cut).nd1_mapScore (by simp) ..

@[simp] theorem nd1_place_zero :
    (place e F).nd1 0 = F.nd1 0 :=
  (Sb.tileHom E (places e).cut).nd1_mapScore_zero (by simp) ..

@[simp] theorem nd2_place_zero :
    (place e F).nd2 0 = F.nd2 0 :=
  (Sb.tileHom E (places e).cut).nd2_mapScore_zero (by simp) ..

end OAI.NumberTheory.Langlands.Separation
