module

public import OAI.NumberTheory.Langlands.Shutter.Facets

/-! Shutters through persistent facets. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Shutter
attribute [local instance] Ranked.completeLattice

variable {C D : Ac} [Abel C] [Abel D] {X : C} {Y : D}
  [Ranked (Sb X)] [Ranked (Sb Y)] [RankCC (Sb X)] [RankCC (Sb Y)]
  {f : RankMono (Sb X) (Sb Y)}
  {ι : Type*}

namespace Cohere
variable {g : ι → Shutter X} (h : Cohere g) (p : ∀ i, (g i).Persists f)

include h p
lemma meet_persists : h.meet.Persists f :=
  (h.compl.join_persists (fun i => (p i).compl)).compl

lemma map_iInf :
    f (⨅ i, (g i).lit) = ⨅ i, f (g i).lit := by
  have k : Cohere (fun i => (p i).after) := fun _ _ => Persists.compat _ _ (h ..)
  have l : f h.meet.lit ≤ k.meet.lit := le_iInf fun i => f.monotone (iInf_le _ i)
  have d : f h.meet.dim = k.meet.dim := h.compl.map_iSup (fun i => (p i).compl)
  have b := (h.meet_persists p).codisjoint.eq_top
  rw [d] at b
  refine le_antisymm l ?_
  change k.meet.lit ≤ f h.meet.lit
  nth_rw 1 [←inf_top_eq k.meet.lit]
  rw [←b,sup_comm,←inf_sup_assoc_of_le _ l,k.meet.lit_inf_dim,bot_sup_eq]

end Cohere

namespace Facets
variable (r : Facets X ι) {u : ι → Sb X}

lemma piece (w : ∀ i, u i ≤ r.part i) (i) :
    r.part i ⊓ (⨆ j, u j) = u i := by
  have l : (⨆ j, u j) ≤ (r.tab i).dim ⊔ u i := by
    refine iSup_le fun j => ?_
    by_cases e : j = i
    · subst j; exact le_sup_right
    · exact (w j).trans ((r.apart e).trans le_sup_left)
  refine le_antisymm ((inf_le_inf le_rfl l).trans ?_) (le_inf (w _) (le_iSup u i))
  rw [←inf_sup_assoc_of_le _ (w i)]
  erw [lit_inf_dim,bot_sup_eq]

lemma through {V : Sb X} (w : ∀ i, u i ≤ r.part i) (h : r.Holds V) :
    V ⊓ (⨆ i, u i) = ⨆ i, V ⊓ u i := by
  rw [←r.pieces (fun i => (h i).inf (r.holds_iSup w i))]
  exact iSup_congr fun i => by rw [inf_left_comm,r.piece w]

lemma Persists.map_sum {r : Facets X ι} (p : r.Persists f) (w : ∀ i, u i ≤ r.part i) :
    f (⨆ i, u i) = ⨆ i, f (u i) := by
  rw [←p.after.pieces (p.holds (r.holds_iSup w))]
  exact iSup_congr fun i => ((p i).map_inf (r.holds_iSup w i)).symm.trans
    (congrArg f (r.piece w i))

end OAI.NumberTheory.Langlands.Shutter.Facets
