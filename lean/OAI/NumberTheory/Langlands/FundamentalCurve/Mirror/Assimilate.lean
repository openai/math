module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Carry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Foil

/-! Assembling samples. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Hull
open scoped Ac
set_option autoImplicit false

variable {N C : Ac.{0}} [Abel N] [Abel C]
variable {ι : Type} [Fintype ι] {Y : ι → N} {X : C}
variable {F : ι → AF N C} {e : ∀ i, Mor (F i (Y i)) X}

lemma semble_sample {I J : Type} [Fintype J] {t : ∀ i, Tape I (Y i)} {v : Tape I X}
    (hf : ∀ i, (F i).Exact) (hc : ∀ i, (t i).Carry v (F i) (e i)) (p : J → I) :
    semble F e _ (fun i => (t i).sample (Col.copies J (Y i)) p) ≤
      v.sample (Col.copies J X) p := by
  refine Finset.sup_le (fun i _ => (hc i).sample_le (hf i) _ _ _ (fun j => ?_) p)
  exact Pack.map_proj (((Col.num J).pack _).af (F i)) _ (e i) _


open bip

lemma semble_graph {f : ∀ i, Mor (Y i) (Y i)} {g : Mor X X}
    (h : ∀ i, e i ≫ₐ g = (F i).map (f i) ≫ₐ e i) :
    semble F e (.plus .one .one) (fun i => (f i).graph) ≤ g.graph := by
  apply (semble_le ..).mpr
  intro i
  rintro _ ⟨x,rfl⟩
  rw [Mor.mem_pull,Mor.mem_graph]
  simp only [← Mor.seq_apply]
  let c := Col.plus .one .one
  have proj j : encol (F i) (e i) c ≫ₐ (c.pack X).proj j =
      (F i).map ((c.pack (Y i)).proj j) ≫ₐ e i := Pack.map_proj ((c.pack _).af _) ..
  have p := proj (.inl ())
  have q := proj (.inr ())
  change _ ≫ₐ fst ≫ₐ aid _ = (F i).map (fst ≫ₐ aid _) ≫ₐ _ at p
  change _ ≫ₐ snd ≫ₐ aid _ = (F i).map (snd ≫ₐ aid _) ≫ₐ _ at q
  simp only [Mor.seq_aid] at p q
  have eq : (f i).graph.incl ≫ₐ fst ≫ₐ f i = (f i).graph.incl ≫ₐ snd :=
    Mor.ext (fun y => by simpa using Mor.mem_graph.mp ((f i).graph.incl_mem y))
  erw [Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,
    ← Mor.seq_assoc _ fst,p,q,Mor.seq_assoc,h,
    ← Mor.seq_assoc _ _ (e i),← AF.map_seq,
    ← Mor.seq_assoc,← AF.map_seq,eq,AF.map_seq,Mor.seq_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
