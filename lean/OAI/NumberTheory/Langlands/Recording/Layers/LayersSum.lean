module

public import OAI.NumberTheory.Langlands.Recording.Layers.LayersLink
public import OAI.NumberTheory.Langlands.BiproConcrete

import OAI.NumberTheory.Langlands.AbelSbBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Layers

open scoped Ac

variable {C : Ac} {L : Type}

@[expose, instance_reducible] def move {X Y : C} (P : Layers X L) (e : IsoA X Y) : Layers Y L :=
  { P with inc := fun l => P.inc l ≫ₐ e.hom }

lemma link_move {X Y : C} (P : Layers X L) (e : IsoA X Y) :
    P.Link (P.move e) e (fun _ => .refl _) :=
  fun l => ⟨.refl _, by simp [move], by simp [move]⟩

variable {S : Type*} [Finite S] {X : S → C}

variable (P : ∀ s, Layers (X s) L)

@[expose, instance_reducible] def sum : Layers (bipro X) L where
  source l := bipro (fun s => (P s).source l)
  obj l := bipro (fun s => (P s).obj l)
  inc l := bipro.map (fun s => (P s).inc l)
  read l := bipro.map (fun s => (P s).read l)

lemma compatible_incl (s : S) :
    (P s).Compatible (sum P) (bipro.incl X s) (fun l => bipro.incl (fun s => (P s).obj l) s) :=
  fun l => ⟨bipro.incl (fun s => (P s).source l) s,
    (bipro.incl_map (fun s => (P s).inc l) s).symm,
    (bipro.incl_map (fun s => (P s).read l) s).symm⟩

lemma compatible_proj (s : S) :
    (sum P).Compatible (P s) (bipro.proj X s) (fun l => bipro.proj (fun s => (P s).obj l) s) :=
  fun l => ⟨bipro.proj (fun s => (P s).source l) s, bipro.map_proj .., bipro.map_proj ..⟩

variable [Abel C] [Finite L]

lemma span_sum (a : Set L) :
    (sum P).span a = Sb.prodPi (fun s => (P s).span a) :=
  le_antisymm
    (Sb.le_prodPi_iff.mpr fun s => (compatible_proj P s).span _)
    (Sb.prodPi_le_iff.mpr fun s => Mor.push_le_iff.mp ((compatible_incl P s).span _))

lemma adapted_sum [PartialOrder L] (h : ∀ s, (P s).Adapted) :
    (sum P).Adapted where
  top := by simp [span_sum, fun s => (h s).top]
  epic l := (bipro.epic_map_iff _).mpr fun s => (h s).epic l
  early l := by
    rw [span_sum]
    dsimp only [sum]
    rw [bipro.ker_map, bipro.pull_prodPi]
    exact Sb.prodPi_le_prodPi.mpr fun s => (h s).early l
  late l := by
    rw [span_sum]
    dsimp only [sum]
    rw [bipro.ker_map, bipro.pull_prodPi]
    exact Sb.prodPi_le_prodPi.mpr fun s => (h s).late l

lemma valid_sum [LinearOrder L] (h : ∀ s, (P s).Valid) :
    (sum P).Valid :=
  (adapted_sum P (fun s => (h s).adapted)).valid

lemma sum_cut [LinearOrder L] (l : L) (T : ∀ s, Sb (X s)) :
    (sum P).cut l (Sb.prodPi T) = Sb.prodPi (fun s => (P s).cut l (T s)) := by
  rw [cut, span_sum, ← Sb.prodPi_sup]
  dsimp only [sum]
  rw [bipro.pull_prodPi, bipro.push_prodPi]
  rfl

end OAI.NumberTheory.Langlands.Recording.Layers
