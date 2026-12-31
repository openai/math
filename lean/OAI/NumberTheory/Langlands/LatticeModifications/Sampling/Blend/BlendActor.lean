module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Blend
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
import OAI.NumberTheory.Langlands.WittVector.Unit

/-! # Blending actor lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Blend
open Wall Shape Filter CategoryTheory

variable {R : Roster} {A B C : R.Alg}
variable {I : Type} {l : Filter I} {f : A ⟶ B} {π : I → (A ⟶ C)}

def entries (x : R.Jet ⊤ A) (n) := (R.unjet _ x).coeff n

lemma entries_map (f : A ⟶ B) (x) (n) : entries (R.jetMap ⊤ f x) n = f (entries x n) := by
  rw [entries,←R.map_unjet,WittVector.map_coeff]; rfl

variable [PerfectRing A R.p] [PerfectRing B R.p] [PerfectRing C R.p]

lemma entries_inj : Function.Injective (entries (A := A)) := by
  intro x y e
  apply unjet_bijective.injective
  ext i
  exact congrFun e i

lemma entries_surj : Function.Surjective (entries (A := A)) := by
  intro g
  obtain ⟨x,h⟩ := unjet_bijective.surjective (WittVector.mk R.p g)
  exact ⟨x,funext fun i => by simp [entries,h]⟩

lemma entry_unit (x : R.Jet ⊤ A) : IsUnit x ↔ IsUnit (entries x 0) := by
  rw [← isUnit_map_iff (RingEquiv.ofBijective (R.unjet A) unjet_bijective)]
  exact WittVector.isUnit_iff_coeff_zero _


variable (h : Blend l f.hom.toRingHom (fun i => (π i).hom.toRingHom))
include h

lemma jet : Blend l (R.jetMap ⊤ f) (fun i => R.jetMap ⊤ (π i)) where
  surj := by
    intro y
    choose x e using fun n => h.surj (entries y n)
    obtain ⟨a,rfl⟩ := entries_surj x
    exact ⟨a,entries_inj (funext fun n => (entries_map ..).trans (e n))⟩
  split := by
    constructor
    · intro x y e
      apply entries_inj
      funext n
      refine h.split.injective (funext fun i => ?_)
      change (π i) _ = (π i) _
      rw [←entries_map,←entries_map]
      exact congrArg (entries · n) (congrFun e i)
    intro g
    choose x e using fun n => h.split.surjective (fun i => entries (g i) n)
    obtain ⟨a,rfl⟩ := entries_surj x
    exact ⟨a,funext fun i => entries_inj (funext fun n =>
      (entries_map ..).trans (congrFun (e n) i))⟩
  family := by
    simp only [entry_unit,entries_map]
    exact fun u => h.family u
  germ e := entries_inj (funext fun n => by
    rw [entries_map,entries_map]
    refine h.germ ?_
    filter_upwards [e] with i q
    change (π i) _ = (π i) _
    rw [←entries_map,←entries_map,q])


lemma actor {S : Shape R} (q : S.inputs A) (a : S.Actor ⊤ B)
    (ha : a.Fits (S.inputs.map f q)) :
    ∃ b : S.Actor ⊤ A, b.Fits q ∧ Actor.map f b = a := by
  have eq (k) : R.jetMap ⊤ f (S.tags ⊤ q k) = S.tags ⊤ (S.inputs.map f q) k :=
    R.map_tag _ f _
  choose b e using fun i j => h.jet.edge (eq ⟨i,j⟩)
    (⟨_,ha i j⟩ : ((S.profile i).step j).Edge _)
  choose g m using fun i => h.jet.gauge (a i).2
  exact ⟨fun i => (fun j => (b i j).val,g i),fun i j => (b i j).property,
    funext fun i => Prod.ext (funext fun j => congrArg Subtype.val (e i j)) (m i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Blend
