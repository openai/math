module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Retinue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Seal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open Program
open scoped Ac

namespace Retinue
variable {x : Word e} {p : e.Packet} (a : Song x p) (d : Compatible p x.pkt)

abbrev obj (v : Vtx 1) := (convoy a).board.obj v

lemma bot_tag : (obj a ⊥).tag = 0 := by
  change 0 + level (⊥ : Vtx 1) • payment x p = 0
  rw [levelB,zero_smul,add_zero]

lemma top_tag : (obj a ⊤).tag = payment x p := by
  change 0 + level (⊤ : Vtx 1) • payment x p = _
  rw [levelT,one_smul,zero_add]

lemma wt (v : Vtx 1) : weight M (obj a v).box = weight M p.val.box := by
  funext i
  refine Finset.sum_congr rfl fun k _ => ?_
  change (M.bench i).rank ((atom p i k).aux ⊗ₒ tUnit _) = (M.bench i).rank (atom p i k).aux
  simp

lemma bot_grade (i k) : (((obj a ⊥).box i).term k).g = 0 := zero_add _

lemma top_grade (i k) : (((obj a ⊤).box i).term k).g = deg (text x p i k) := zero_add _

lemma footprint (v) : In e.st (obj a v).box.use (together x.text (addr p)) :=
  .of_forall fun i => Batch.use_subset _ _ fun k => by
    rcases vbit v with rfl|rfl
    · rw [word,bot_grade,undeg_zero]; exact Finset.empty_subset _
    · rw [word,top_grade,undeg_deg]
      exact Finset.union_subset_union (le_refl _) (p.val.box.subset_use i k)

include d

lemma info :
    ∀ᶠ i in e.st.U.f, ∀ k,
      deg (text x p i k) = (atom p i k).g + deg (x.text i) ∧
      (text x p i k).width = (payment x p).year i := by
  have away : Away e.st x.text (addr p) := x.addr_eq ▸ (compat.mp d).symm
  filter_upwards [away,(parcel p).term,x.ok.width] with i r s u k
  have t : Disjoint (x.text i) (word (atom p i k)) := r.mono_right (p.val.box.subset_use i k)
  have ⟨g,w⟩ := s k
  exact ⟨(deg_union t).trans ((add_comm ..).trans (congrArg (· + _) g)),
    (Tokens.width_union t).trans (congrArg₂ _ u w)⟩

lemma ok (v) : e.program.ok (obj a v) := by
  have u := (x.own.join (own p)).of (footprint a v)
  refine e.ok_iff.mpr ⟨⟨?_,u.toAllowed,?_⟩,u,?_⟩
  · rcases vbit v with rfl|rfl
    · rw [bot_tag]; exact .const e.st.F.supports_zero
    · rw [top_tag]; exact x.ok.approaches.add (parcel p).approaches
  · filter_upwards [info d] with i s k
    dsimp only
    rcases vbit v with rfl|rfl
    · rw [word,bot_grade,bot_tag,undeg_zero]
      exact ⟨deg_empty,Tokens.width_empty⟩
    · rw [word,top_grade,top_tag,undeg_deg]
      exact ⟨rfl,(s k).2⟩
  · rw [wt]; exact (parcel p).bound

@[instance_reducible]
def deck (v : Vtx 1) : e.Packet := ⟨_,ok a d v⟩

lemma candidate (b : e.Basic) (h : Concert a) : e.loom.Candidate (convoy a) where
  ok := ok a d
  motion := motion a h
  legal := legal a b h
  sound := by
    filter_upwards [info d] with i s k
    rw [show (convoy a).fee.year i = _ from (s k).2.symm]
    exact ⟨soundHop _ (a i k),widthHop _ (a i k)⟩

lemma top_perm (b : e.Basic) : Nonempty (deck a d ⊤ ≅ pair d) := by
  refine bridgePerm b ((top_tag a).trans (add_comm ..)) ?_
  filter_upwards [info d,b.good] with i s g
  refine ⟨⟨⟨fun k => (k,()), Prod.fst, fun _ => rfl, fun _ => rfl⟩,
    fun k => (top_grade a i k).trans (s k).1,
    fun _ => .refl _⟩,fun k => ?_⟩
  change e.guard.Clear i (.refl _)
  simp only [Guard.Clear, IsoA.refl, AF.map_aid]
  exact ⟨g.id _,g.id _⟩

end Retinue

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
