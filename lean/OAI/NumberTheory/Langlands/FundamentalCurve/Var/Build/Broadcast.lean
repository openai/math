module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Sonar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Rig


/-!
# Window and target tracks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

variable (E : World R clock)
abbrev ferry := (vessel m).ship ⊗ₒ E
abbrev marks := ∀ i, Sb ((ferry m E).rep i)

def send (i) : Mor (gen (ferry m E) i) (gen (m.amb ⊗ₒ E) i) :=
  (vessel m).send i ▷ₐ gen E i

def target (u : marks m E) : Sb (m.amb ⊗ₒ E) :=
  ((vessel m).dock ▷ₐ E).push ((plan R clock).sub _ u)

lemma target_tracks (u : marks m E) :
    Track (target m E u) (fun i ↦ (send m E i).push (R.nGen.sub (u i))) :=
  (Track.of_raw (ferry m E) u).push ((vessel m).arrow.wr E)

namespace Bid.Win
variable {b : Bid T A} (w : b.Win)
variable {r s : ℝ} (lo : 0 ≤ r) (l : r ≤ s) (hi : s ≤ b.v)

abbrev path (i) := send m E i ⊗ₐ w.pay i

abbrev check (r s) := (meter T).window w.stamp r s

include lo l hi

lemma receipt : w.board.Receipt (w.check r s).map (fun _ _ _ ↦ some (r,s)) :=
  w.slot.receipt (fun _ _ _ ↦ ⟨_,_,_,_,rfl,rfl,lo,l,hi⟩)

lemma audit_window {S raw} (a : Audit (w.path m E) raw S) (u : marks m E) :
    Audit (w.path m E)
      (fun i ↦ raw i ⊓ (R.nGen.sub (u i)).boxPlus ((T.d i).ker (b.w i) (some (r,s))))
      (S ⊓ (target m E u).boxPlus (w.check r s).map.ker) := by
  have h := w.receipt lo l hi
  apply a.meet ((target_tracks m E u).box h.shows)
  filter_upwards [sends m,h.cover] with i g h
  have mf : (send m E i).Monic := g.tensor (IsoA.refl _).hom_monic
  rw [path, pre_box,mf.pull_push]
  congr 1
  exact ((w.board.paper.tick i).pay.pull_push _).trans
    ((sup_eq_left.mpr h).trans (b.bill_eq _ (fun _ ↦ some (r,s))))

end Bid.Win
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
