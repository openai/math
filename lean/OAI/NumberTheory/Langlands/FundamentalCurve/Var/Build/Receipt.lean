module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board.Good


/-!
# Receipts for further payments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {ι κ ν τ : Type}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}
variable {d : I → Deck t}

open Filter Topology

omit [Arith.Compatible R] in
lemma Track.codim {S : Sb X} {s} (h : Track S s) :
    Tendsto (fun i ↦ codim (s i)) U.f (𝓝 (codim S)) :=
  (tendsto_len X).sub h.rank

lemma Track.box {S : Sb X} {T : Sb Y} {s t}
    (h : Track S s) (g : Track T t) :
    Track (S.boxPlus T) (fun i ↦ (s i).boxPlus (t i)) := by
  simp only [Sb.boxPlus, ← Sb.tensor_top, ← Sb.top_tensor]
  exact (h.tensor (.top _)).sup ((top _).tensor g)

namespace Board
variable [Fintype ι] [Fintype κ]

/-- Evidence for an epic exit checking portions of slots. Its kernel
is represented by the tickwise aggregate loss, containing the existing
loss eventually. -/
structure Receipt (p : Board d ι X) (f : Mor X Y) (b : I → ι → Tickets) : Prop where
  ep : f.Epic
  shows : p.paper.Shows f.ker (fun i ↦ bill (p.row i) (b i))
  cover : ∀ᶠ i in U.f, (p.paper.tick i).pay.ker ≤ bill (p.row i) (b i)

variable {p : Board d ι X} {q : Board d κ Y}
variable {a : I → ι → Layout}

lemma Good.receipt (h : p.Good a) : p.Receipt (aid X) (fun i j ↦ (a i j).all) where
  ep := (IsoA.refl _).hom_epic
  shows := by
    rw [Mor.ker_aid]
    refine (Track.bot X).congr_all fun i ↦ ?_
    dsimp only
    rw [← h.ker, Mor.push_ker]
  cover := Eventually.of_forall fun i ↦ (h.ker i).le

namespace Receipt

lemma pair {f : Mor X Z} {g : Mor Y W} {b : I → ι ⊕ κ → Tickets}
    (h : p.Receipt f (fun i j ↦ b i (.inl j)))
    (k : q.Receipt g (fun i j ↦ b i (.inr j))) :
    (p.pair q).Receipt (f ⊗ₐ g) b where
  ep := h.ep.tensor k.ep
  shows := by
    rw [ker_pair]
    refine (Track.box h.shows k.shows).congr_all fun i ↦ ?_
    change _ = (_ ⊗ₐ _).push (bill (pairSlats (p.row i) (q.row i)) _)
    rw [bill_pair, image_pair (p.paper.tick i).ep (q.paper.tick i).ep]; rfl
  cover := by
    filter_upwards [h.cover, k.cover] with i l r
    change (_ ⊗ₐ _).ker ≤ bill (pairSlats (p.row i) (q.row i)) _
    rw [ker_pair, bill_pair]
    exact Sb.boxPlus_mono l r

lemma batch (s : Shape) {X Y : s.pos → World R U} (p : ∀ i, Board d Unit (X i))
    (f : ∀ i, Mor (X i) (Y i))
    {b : I → s.pos → Tickets} (h : ∀ j, (p j).Receipt (f j) (fun i _ ↦ b i j)) :
    (Board.batch s p).Receipt (s.map f) b := by
  induction s with
  | one =>
    let a : I → Empty → Layout := fun _ ↦ Empty.elim
    rw [show b = (fun i j ↦ (a i j).all) from funext fun _ ↦ funext fun j ↦ Empty.elim j]
    exact (Good.unit (a := a)).receipt
  | leaf => exact h ()
  | pair _ _ l r =>
    exact pair (l _ _ (fun j ↦ h (.inl j))) (r _ _ (fun j ↦ h (.inr j)))

variable {f : Mor X Y} {b : I → ι → Tickets}

lemma length (h : p.Receipt f b) (g : p.Good a) :
    Tendsto (fun i ↦ ∏ j, (a i j).out (d i) (b i j)) U.f (𝓝 (len _ Y)) := by
  rw [← codim_epic h.ep]
  apply (Track.codim h.shows).congr'
  filter_upwards [h.cover] with i hi
  exact (codim_image (p.paper.tick i).ep hi).trans ((g.fit i).codim_bill _)

lemma factor {f' : Mor X Z} {b'}
    (h : p.Receipt f b) (g : p.Receipt f' b')
    (l : ∀ᶠ i in U.f, bill (p.row i) (b i) ≤ bill (p.row i) (b' i)) :
    ∃ k, f ≫ₐ k = f' :=
  h.ep.exists_desc _ (Track.le h.shows g.shows <|
    l.mono fun _ h ↦ Mor.push_mono _ h)

lemma inf (h : p.Receipt f b) (r : Rule d ι) :
    p.paper.Shows (p.eval r ⊓ f.ker)
      (fun i ↦ p.raw r i ⊓ bill (p.row i) (b i)) := by
  apply (Track.inf (p.shows r) h.shows).congr
  filter_upwards [h.cover] with i hi
  rw [← Mor.push_inf_pull, Mor.pull_push, sup_eq_left.mpr hi]

end Receipt

lemma exists_receipt (p : Board d ι X) (b : I → ι → Tickets)
    (h : ∀ i, (p.paper.src i).space.Clear (bill (p.row i) (b i)))
    (g : ∀ᶠ i in U.f, (p.paper.tick i).pay.ker ≤ bill (p.row i) (b i)) :
    ∃ Y, ∃ f : Mor X Y, p.Receipt f b := by
  obtain ⟨S,k⟩ := p.paper.exists_shows _ h
  exact ⟨_, S.proj, S.proj_epic, S.ker_proj.symm ▸ k, g⟩

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
