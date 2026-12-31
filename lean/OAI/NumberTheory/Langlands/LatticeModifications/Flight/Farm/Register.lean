module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Tablet
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Rectangle.Tap
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# One year at the bank

From slow cuts nearly captured by the total cut under every entry,
extract slow-wire cuts nearly captured when beam-multiplied into
that total cut (`clearance`). Obtain columns via the offer, then
realize these as entries, already *before* the frozen grain.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm

open Supply PIT Tender Tablet
open scoped Ac

variable {I : Type} {M : Machine I} {i : I}

section
variable {J : Type} [Fintype J] [Unique J]
variable {W Y Z : Tokens} {S T : M.N i} {u v : Pkt (M.N i) Grade}
variable (p : Lamp (M.bench i))

lemma clearance (r : p.Full)
    (x : View J u W S) (z : View J v Z T)
    (h : deg W + deg Y = deg Z)
    (K : Sb (light p u)) (H : Sb (light p v))
    {d} (cost : ∀ f, (len p.C).rk (K.incl ≫ₐ read p f ≫ₐ H.proj) ≤ d)
    {high} (budget : high + d ≤ (len p.C).sb K)
    {l} (hl : 0 < l) (nor : (M.bench i).rank S = 1/l)
    {η} (pos : 0 < η) :
    ∃ L : Sb (p.eye.eval (M.V i W)), high*l ≤ (len p.C).sb L ∧
      ∀ a, Mor.range a ≤ L →
        (len p.C).rk (p.eye.active.wr (beam p.eye ((M.book i).mul W Y Z) a) T ≫ₐ
            (panel p z).hom ≫ₐ H.proj) ≤ d+η := by
  let g := p.eye.eval.map ((tAssoc ..).inv ≫ₐ (M.book i).mul W Y Z ▷ₐ T) ≫ₐ
    (panel p z).hom ≫ₐ H.proj
  obtain ⟨w⟩ := r.runs
  have cst c : (len p.C).rk (((panel p x).inv.push K).incl ≫ₐ p.eye.active.wl _ c ≫ₐ g) ≤ d := by
    obtain ⟨f,hf⟩ := imprint p r.rich x z h c
    unfold g
    rw [(len _).rk_incl_seq, ← Mor.seq_push, ← raₐ% hf, IsoA.inv_hom_seq,
      ← (len _).rk_incl_seq]
    exact cost f
  obtain ⟨L,bound,money⟩ := Rectangle.clear w r.rich _ g cst pos hl nor
  rw [(len _).sb_push_monic (panel p x).inv_monic] at bound
  refine ⟨L,(mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr budget) hl.le).trans bound,?_⟩
  intro a ha
  rw [beam_wr, beam, Mor.seq_assoc, Mor.seq_assoc]
  apply ((len _).rk_seq_le_right ..).trans
  apply le_trans _ money
  apply (len _).sb_mono
  change (_ ≫ₐ g).range ≤ _
  rw [Mor.range_seq,Mor.range_seq,Sb.range_incl]
  apply g.push_mono
  have eq := w.cyl_push (M.V i Y ⊗ₒ T) a ⊤
  rw [w.cyl_top,Mor.push_top,Mor.push_top] at eq
  rw [← eq,← sup_eq_right, ← w.cyl_sup,sup_eq_right.mpr ha]

end

public abbrev ballast (b : Farm M) (i) := b.P i ⊗ₒ b.frozen.aux i

section
variable {C : Ac} [Abel C] [Measured C] {J : Type} [Fintype J]

/-- Monic on the targets suffices. -/
public lemma assembly {X Y : J → C} {U V : C}
    (f : ∀ j, Mor (X j) U) (g : ∀ j, Mor (Y j) V)
    (i : ∀ j, Mor (X j) (Y j)) {q : Mor U V} (mono : q.Monic)
    (h : ∀ j, i j ≫ₐ g j = f j ≫ₐ q) :
    (len C).sb (Finset.univ.sup fun j => (f j).range) ≤
      (len C).sb (Finset.univ.sup fun j => (g j).range) := by
  rw [← (len C).sb_push_monic mono]
  apply (len C).sb_mono
  rw [Mor.push_le_iff]
  refine Finset.sup_le fun j hj => Mor.push_le_iff.mp ?_
  rw [← Mor.range_seq, ← h]
  exact (Mor.range_seq_le ..).trans (Finset.le_sup (f := fun u => (g u).range) hj)
end

namespace Saddle

variable {b : Farm M} {n : ℕ} {s : Saddle b n}

local notation "Duo" => Unit × Unit
local instance : Unique (Unit × Unit) := ⟨inferInstance,fun _ => Subsingleton.elim ..⟩

def core (w : Grain M.N) : View Unit (w.box i) (w.w i) (w.aux i) :=
  ⟨Equiv.refl _, fun _ => ⟨rfl,.refl _⟩⟩

namespace Placed

variable (p : s.Placed i)
include p

lemma areaZ :
    deg (s.g.w i) + deg (b.frozen.w i) = deg (s.Z i) :=
  (CatWords.mk p.frozen (s.finalZ i)).add

lemma areaY (j : Fin n) :
    deg ((s.a j).w i) + deg (b.frozen.w i) = deg (s.Y i j) :=
  (CatWords.mk (p.frozen.mono_left (s.small i j)) (p.finalY j)).add

lemma areaW (j : Fin n) :
    deg (s.W i j) + deg ((s.a j).w i) = deg (s.g.w i) :=
  (CatWords.mk (p.split j).2 (p.split j).1).add

lemma area (j : Fin n) :
    deg (s.W i j) + deg (s.Y i j) = deg (s.Z i) := by
  rw [← p.areaY j, ← add_assoc, p.areaW, p.areaZ]

abbrev last : View Duo (b.whole s.g i) (s.Z i) (b.ballast i) :=
  tandem (core s.g) (core b.frozen) p.areaZ

abbrev first (j : Fin n) : View Duo (b.whole (s.a j) i) (s.Y i j) (b.ballast i) :=
  tandem (core (s.a j)) (core b.frozen) (p.areaY j)

omit p in
def mid (j : Fin n) :
    View Duo ((s.slow j).box i) (s.W i j) ((s.slow j).aux i) :=
  (core (s.slow j)).reindex ⟨Prod.fst,fun x => (x,x),fun _ => rfl,fun _ => rfl⟩

omit p in
lemma cost {B : Batch M.N} {T W} (x : View Duo (B i) W T) :
    len _ (glow b.p B i) =
      (b.p i).eye.scale * ((M.bench i).rank (M.V i W) * (M.bench i).rank T) := by
  change len _ (light (b.p i) (B i)) = _
  rw [← (M.bench i).rank_tensor, ← (b.p i).eye.len_eval]
  exact (len _).iso (panel (b.p i) x).symm


public lemma last_cost :
    len _ (glow b.p (b.whole s.g) i) =
      (b.p i).eye.scale *
        ((M.bench i).rank (M.V i (s.Z i)) * (M.bench i).rank (b.ballast i)) :=
  cost p.last

public lemma first_cost (j : Fin n) :
    len _ (glow b.p (b.whole (s.a j)) i) =
      (b.p i).eye.scale *
        ((M.bench i).rank (M.V i (s.Y i j)) * (M.bench i).rank (b.ballast i)) :=
  cost (p.first j)

omit p in
public lemma mid_cost (j : Fin n) :
    len _ (glow b.p (s.slow j).box i) =
      (b.p i).eye.scale *
        ((M.bench i).rank (M.V i (s.W i j)) * (1 / s.unit i j)) := by
  rw [← s.slow_rank]
  exact cost (mid j)

end Placed

public abbrev Leaf (s : Saddle b n) (i) (j) := Slate ((s.a j).box i) (s.g.box i)
public abbrev castoff {j} (f : s.Leaf i j) :
    Mor (glow b.p (b.whole (s.a j)) i) (glow b.p (b.whole s.g) i) :=
  read (b.p i) (f.wr (b.frozen.box i))

public theorem register (p : s.Placed i) (full : (b.p i).Full)
    {high low m} (offer : s.Offer high low m i)
    (K : ∀ j, Sb (glow b.p (s.slow j).box i))
    (H : Sb (glow b.p (b.whole s.g) i))
    {d : Fin n → ℝ}
    (cost : ∀ j f, (len _).rk ((K j).incl ≫ₐ read (b.p i) f ≫ₐ H.proj) ≤ d j)
    (budget : ∀ j, high + d j ≤ (len _).sb (K j))
    {η} (pos : 0 < η) :
    ∃ f : ∀ t : Fin n × Fin m, s.Leaf i t.1,
      (∀ t, (len _).rk (castoff (f t) ≫ₐ H.proj) ≤ d t.1 + η) ∧
      low * (b.rate i * (M.bench i).rank (b.ballast i)) ≤
        (len _).sb (Finset.univ.sup fun t => (castoff (f t)).range) := by
  choose L large bound using fun j =>
    clearance (b.p i) full (Placed.mid j) p.last (p.area j) (K j) H
      (cost j) (budget j) (s.unit_pos i j) (s.slow_rank j i) pos
  obtain ⟨a,le,size⟩ := offer L large
  let x := fun t : Fin n × Fin m => beam (b.p i).eye (s.ray i t.1) (a t)
  let y := fun t => (b.p i).eye.active.wr (x t) (b.ballast i)
  let z := panel (b.p i) p.last
  let q := fun j => panel (b.p i) (p.first j)
  have build (t : Fin n × Fin m) : ∃ f : s.Leaf i t.1, (q t.1).hom ≫ₐ castoff f = y t ≫ₐ z.hom :=
    inscribe (b.p i) full.rich (core (s.a t.1)) (core s.g) (core b.frozen)
      (p.areaY t.1) p.areaZ ((add_comm ..).trans (p.areaW t.1)) (a t)
  choose f h using build
  refine ⟨f, ?_, ?_⟩
  · intro t
    rw [← (len _).rk_epic_seq (q t.1).hom_epic, raₐ% h t]
    exact bound t.1 (a t) (le t)
  · apply le_trans _ (assembly y _ _ z.hom_monic h)
    obtain ⟨w⟩ := full.runs
    unfold y
    rw [pad _ w, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right size ((M.bench i).rank_nonneg _)

end Saddle
end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
