module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-!
# Ledgers of model charges

We require conservation under refinement against any test in the old
fee readings, not just aggregate conservation. Crop charges can be
signed outside the positive cone.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG
variable {R : Roster} {S : Shape R}

namespace Farm

variable {O P Q : Layer S} {M : Farm O} {N : Farm P} {T : Farm Q}

namespace Transplant

def Preserves (f : M.Transplant N) (a b : ℝ) (C : M.Crop) (D : N.Crop) : Prop :=
  ∀ ls (test : (VDivR M.param → ℝ) → ℝ),
    ∑ i, test (fun d => b * (D.row i).eval (f.fee d)) *
        D.mass (ls.map (EPicR.pull f.map)) i =
      ∑ i, test (fun d => a * (C.row i).eval d) * C.mass ls i

variable {a b c : ℝ} {C : M.Crop} {D : N.Crop} {E : T.Crop}
  {f : M.Transplant N} {g : N.Transplant T}

lemma preserves_id : (id M).Preserves a a C C := by
  intro ls _
  have h : ls.map (EPicR.pull (id M).map) = ls := by
    induction ls with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, ih]; exact congrArg (· :: _) (EPicR.pull_id _)
  rw [h]; rfl


namespace Preserves

lemma comp (hg : g.Preserves b c D E) (hf : f.Preserves a b C D) :
    (g.comp f).Preserves a c C E := by
  intro ls test
  have h : ls.map (EPicR.pull (g.comp f).map) =
      (ls.map (EPicR.pull f.map)).map (EPicR.pull g.map) := by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => EPicR.pull_comp g.map f.map _
  rw [h, ← hf]
  exact hg _ (fun x => test (fun d => x (f.fee d)))

lemma yield (hf : f.Preserves a b C D) (ls) :
    D.yield (ls.map (EPicR.pull f.map)) = C.yield ls := by
  simpa [Crop.yield] using hf ls (fun _ => 1)

lemma load (hf : f.Preserves a b C D) (hd : C.dim = D.dim)
    (L) (test : (VDivR M.param → ℝ) → ℝ) :
    ∑ i, test (fun d => b * (D.row i).eval (f.fee d)) *
        D.load (EPicR.pull f.map L) i =
      ∑ i, test (fun d => a * (C.row i).eval d) * C.load L i := by
  simpa [Crop.load,hd] using hf (List.replicate C.dim L) test

lemma gross (hf : f.Preserves a b C D) (hd : C.dim = D.dim) (L) :
    D.gross (EPicR.pull f.map L) = C.gross L := by
  simpa [Crop.gross] using hf.load hd L (fun _ => 1)

lemma scale (hf : f.Preserves a b C D) (s) :
    f.Preserves a b (C.scale s) (D.scale s) := by
  intro ls test
  have := hf ls (fun x => test x * s)
  simp only [mul_assoc] at this
  exact this


end Preserves
end Transplant
end Farm

namespace Bunker

structure Ledger (B : Bunker S) where
  crop (i) : (B.M i).Crop

variable {B : Bunker S}

namespace Ledger

variable (L : B.Ledger)

structure Paid : Prop where
  honest (i) : (L.crop i).Honest
  dim (i) : (L.crop i).dim = B.dim
  preserves {i j f} : f ∈ B.moves i j →
    f.Preserves (B.depth i) (B.depth j) (L.crop i) (L.crop j)

def scale (s : ℝ) : B.Ledger := ⟨fun i => (L.crop i).scale s⟩
def trim (P) : (B.trim P).Ledger := ⟨fun i => L.crop i.val⟩
def above (i) : (B.above i).Ledger := L.trim _

namespace Paid

variable {L} (h : L.Paid)
include h

lemma trim (P) : (L.trim P).Paid where
  honest i := h.honest i.val
  dim i := h.dim i.val
  preserves hf := h.preserves hf

lemma above (i) : (L.above i).Paid := h.trim _

lemma scale {s} (hs : 0 ≤ s) : (L.scale s).Paid where
  honest i := (h.honest i).scale hs
  dim i := h.dim i
  preserves hf := (h.preserves hf).scale s

variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

lemma gross (hf : f ∈ B.moves i j) (x) :
    (L.crop j).gross (EPicR.pull f.map x) = (L.crop i).gross x :=
  (h.preserves hf).gross (by rw [h.dim,h.dim]) x


lemma load (hf : f ∈ B.moves i j) (x) (test : (B.Fee i → ℝ) → ℝ) :
    ∑ r, test (fun d => B.depth j * ((L.crop j).row r).eval (f.fee d)) *
        (L.crop j).load (EPicR.pull f.map x) r =
      ∑ r, test (fun d => B.depth i * ((L.crop i).row r).eval d) * (L.crop i).load x r :=
  (h.preserves hf).load (by rw [h.dim,h.dim]) x test

end Paid
end Ledger
end Bunker
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
