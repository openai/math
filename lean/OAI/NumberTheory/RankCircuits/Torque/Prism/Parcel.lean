/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Pas.Pack.Route

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.View g}
variable {z : g.R} {S I : Obj.{0}} [HIdx S]
variable {b : Board S V.carrier} {p q : V.Pt} {s t : S → V.Pt}

lemma Packed.smul {P : (S ⟶ᵢ I) → V.Pt} (h : Packed z b P) {a} (m : a ≼ₐ[z] 1) :
    Packed z b (fun i => a • P i) where
  toStacks := h.toStacks
  reg := by have : Legal P := h.reg; legal
  bound d := by
    obtain ⟨r,mr,w⟩ := h.bound d
    exact ⟨_,by trop,w.smul _⟩
  follows _ _ _ u v := by
    rw [Arena.Pt.leak_smul]
    trop only [m,h.follows u v]

namespace Parcel

lemma const (st : Stacks z b) {a : g.R} (ha : a ≼ₐ[z] 1) :
    Parcel z b (V.const a) (fun _ => V.const a) :=
  ⟨_,Packed.const st ha,rfl,rfl⟩

variable (h : Parcel z b p s)
include h

lemma toStacks : Stacks z b := by
  obtain ⟨_,hp,_⟩ := h
  exact hp.toStacks

lemma smul {a} (m : a ≼ₐ[z] 1) :
    Parcel z b (a • p) (fun i => a • s i) := by
  obtain ⟨_,hp,rfl,rfl⟩ := h
  exact ⟨_,hp.smul m,rfl,rfl⟩


lemma shift {a} (m : a ≼ₐ[z] 1) :
    Parcel z b (p.shift a) (fun i => (s i).shift a) := by
  obtain ⟨_,hp,rfl,rfl⟩ := h
  exact ⟨_,hp.shift m,rfl,rfl⟩

lemma seg (k : Parcel z b q t) (a : g.R) :
    Parcel z b (p.seg q a) (fun i => (s i).seg (t i) a) :=
  (h.smul (by trop)).add (k.smul (by trop))

lemma pair [Testable S] [Nonempty S] (k : Parcel z b q t) :
    p.pair q =ₐ[z] rexpect (HDist.unif S) (fun i => (s i).pair (t i)) := by
  have lx := h.reg
  have ly := k.reg
  have d := h.d_sq k
  simp only [Arena.Pt.d_sq,rexpect] at d
  let μ := HDist.measure (HDist.unif S)
  rw [reval_sub (G:=g) μ (by legal) (by legal),
    reval_mul (G:=g) μ 2 (by legal), reval_add (G:=g) μ (by legal) (by legal)] at d
  unfold μ at d
  rw [← rexpect, ← rexpect, ← rexpect] at d
  trop only [h.norm_sq, k.norm_sq, d]

end Parcel
end OAI.NumberTheory.RankCircuits.Pas
