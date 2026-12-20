module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.World
public import OAI.NumberTheory.RankCircuits.Sharp.Batch
public import OAI.NumberTheory.RankCircuits.DeskTheory.Carry
public import OAI.NumberTheory.RankCircuits.DeskTheory.Vanish

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Spectrum
open Sharp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {α β : Type}
variable {x : Desk P α} {y : Desk P β} {f g : α → 𝓞 K}
variable {ι : K →+* F} {b c : Band} {m : ℕ}

namespace DeskTheory.Desk

lemma Vanish.powerTag (h : x.Vanish f) : PowerTag ι b m x f := by
  intro v G j _
  have hz : (x.world v).M.oe G (G.slab j) ((x.world v).signal f) = 0 := by
    let basis := Module.Free.chooseBasis ℤ (𝓞 K)
    apply Over.ext basis
    intro i
    rw [map_zero, Model.coord_oe, World.coord_signal]
    exact h v G _ (G.slab_cell _) ⟨_,_,j.pos, subset_rfl⟩
      (fun a => (basis.repr a i : Ainf v.1))
  rw [World.Tag, hz]
  exact Ideal.zero_mem _

end DeskTheory.Desk

namespace Sharp.PowerTag

lemma carry [WAPI] [IsGalois ℚ K] (h : PowerTag ι b m x f) {g : β → 𝓞 K}
    (hy : x.Carries f y g) : PowerTag ι b m y g := fun v G j hj =>
  World.TagRules.carries_tag (hy v) (G.slab_cell j) ⟨j.a,j.b,subset_rfl⟩ (h v G j hj)

lemma narrow (h : PowerTag ι b m x f) (s : c ⊆ b) : PowerTag ι c m x f :=
  fun v G j hj => h v G j (hj.trans_superset s)

lemma const (x : Desk P α) (a : 𝓞 K) : PowerTag ι b m x (fun _ => a) :=
  (x.vanish_const a).powerTag

lemma add (hf : PowerTag ι b m x f) (hg : PowerTag ι b m x g) : PowerTag ι b m x (f+g) :=
  fun v G j hj => (hf v G j hj).add (hg v G j hj)

lemma sub (hf : PowerTag ι b m x f) (hg : PowerTag ι b m x g) : PowerTag ι b m x (f-g) :=
  fun v G j hj => (hf v G j hj).sub (hg v G j hj)

lemma of_vanish_sub (hf : PowerTag ι b m x f) (h : x.Vanish (g-f)) : PowerTag ι b m x g := by
  simpa only [sub_add_cancel] using h.powerTag.add hf

lemma mul_const (h : PowerTag ι b m x f) (c : 𝓞 K) : PowerTag ι b m x (fun a => f a * c) :=
  have := x.finite
  fun v G j hj => (h v G j hj).mul_const c

lemma sum {I : Type} {s : Finset I} {f : I → α → 𝓞 K}
    (h : ∀ i ∈ s, PowerTag ι b m x (f i)) : PowerTag ι b m x (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const x 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma map (h : PowerTag ι b m x f) (j : K →+* L) (ι' : L →+* F) (hj : ι'.comp j = ι) :
    PowerTag ι' b m x (NumberField.RingOfIntegers.mapRingHom j ∘ f) := by
  have := x.finite
  subst ι
  intro v G k hk
  exact (h v G k hk).map _ _ rfl

lemma one_iff : PowerTag ι b 1 x f ↔ x.Tag b (NumberField.RingOfIntegers.mapRingHom ι ∘ f) := by
  unfold PowerTag Desk.Tag
  simp only [World.tag_one _ _ (Frame.slab_cell ..)]
  rfl

end Sharp.PowerTag
end OAI.NumberTheory.RankCircuits
