module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Trials
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Tow
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.CM
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.Exact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Eventually, no failed reading on any full-null complex. Therefore the
certificate works in any course.
-/

open cpx

variable {c : Course e}

lemma null_full (k : c.Stable) : c.test.null ≤ e.program.test.null := by
  refine e.program.test.thick_null.thick_le ?_
  rintro _ ⟨n,X,g,w,rfl⟩
  exact e.program.test.null_of_rel ⟨_,_,g,k.tile _ w,rfl⟩

lemma unit_full [RoofLaw] (k : c.Stable) {X Y} (f : X ⟶ Y)
    (j : IsIso (c.test.q.h.map f)) : IsIso (e.program.test.q.h.map f) := by
  obtain ⟨Z,_,t⟩ := c.test.Tw.triCat.cone f
  exact (e.program.test.q.exact t).iso₁ (e.program.test.null_iff.mp
    (null_full k Z (c.test.null_iff.mpr ((c.test.q.exact t).iso₁_iff.mp j))))

namespace Trials

open Filter cpx
open scoped Topology

variable {flat : Prop} {a : Crew M D}
  (w : a.Sound e flat) (s : Word e)

lemma cert_packet {p} (h : Beyond s p) {n} (k : n ≠ 0) :
    Cert w s ((cpx.ι _).obj p) n :=
  (domain w s h).mono fun b d => (page w b).reads_of_gap (fun _ => d) (fun _ => k.symm)

variable [MoritaLaw]

lemma noBad {X} (z : e.program.test.null X) :
    ∀ᶠ b in tests w s, ¬(page w b).Bad X := by
  obtain ⟨S,f,u⟩ := witnessed (c := Course.full e) z
  exact ((eventually_all_finite f).mpr fun p _ => has w s p).mono fun b =>
    u (audit w b) b.x


lemma cert_null {X} (z : e.program.test.null X) (d : Cover X (Beyond s)) (n) :
    Cert w s X n := by
  unfold Cert
  filter_upwards [covered w s d,noBad w s z] with b f u
  have ac : Acyclic ((page w b).apply X f) := by_contra fun k => u ⟨f,k⟩
  exact ⟨f,ac n⟩

omit [MoritaLaw] in
lemma isCert [RoofLaw] (k : c.Stable) : c.test.IsCert (Beyond s) (Cert w s) where
  shift n x := x.mono fun b => ((page w b).reads_shift n).mpr
  move {X Y n} f x d i := by
    obtain ⟨Z,z,g,t⟩ := e.program.test.witness_unit f (unit_full k f i)
    unfold Cert at x ⊢
    filter_upwards [x,covered w s d,noBad w s z] with b xb yb u
    have h := (g _).mpr ⟨(page w b).cover xb,yb⟩
    exact (t (page w b) h (by_contra fun j => u ⟨h,j⟩) n).mp xb

end Trials

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
