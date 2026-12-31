module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Residue
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Curb

/-!
# Properties of posted scripts
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Collapse

namespace Post
variable {α : Type} {a : Regalia α} {P Q : Desk}
  {p : Post a P} {q : Post a Q} {k : P.Hom Q} {s : P.Script}

lemma shell_eq (p : Post a P) :
    p.shell = p.fee * a.curb p.x p.fee :=
  a.curb_eq ..

lemma Holds.agree (h : p.Holds s) : P.Agree s p.script := by
  intro d e a b i j
  simp only [script,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at j
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.outer i
  · exact h.win i

lemma Holds.fits (h : p.Holds s) (hs : P.Sound s) : p.Fits := by
  refine Desk.ZeroOn.byScript hs (by simp) ?_
  exact fun _ _ i => ((h.outer i).symm.larger (by simp)).trans ((h.win i).larger (by simp))

lemma Fits.holds (h : p.Fits) : p.Holds p.script := by
  constructor <;>
    intro d a i <;>
    simp only [script,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i <;>
    rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [sub_self]; exact .zero _
  · exact (Desk.ZeroOn.symm h).larger (by simp)
  · exact h
  · rw [sub_self]; exact .zero _

lemma Fits.sound (h : p.Fits) (hc : p.Covers) : P.Sound p.script :=
  ⟨by simpa [script,Covers] using hc, fun i j => h.holds.agree i j⟩

lemma Link.normal (h : p.Link q k) {d : P.Poly} {d' : Q.Poly}
    (i : Q.ZeroOn [Q.top] (k.poly d - d')) :
    Q.ZeroOn [Q.top] (k.poly (a.normal p.x d) - a.normal q.x d') := by
  let R := residue Q [Q.top]
  let F := R.comp k.poly.toRingHom
  rw [← residue_eq]
  change F _ = R _
  have hd : F d = R d' := residue_eq.mpr i
  have hx : F ∘ p.x = R ∘ q.x := funext fun z => residue_eq.mpr (h.lines z)
  rw [a.map_normal,a.map_normal,hx,hd]

lemma Link.nrm (h : p.Link q k) : Q.ZeroOn [Q.top] (k.poly p.nrm - q.nrm) :=
  h.normal (by rw [map_zero,sub_self]; exact .zero _)

lemma Link.shell (h : p.Link q k) : Q.ZeroOn [Q.top] (k.poly p.shell - q.shell) := by
  unfold Post.shell
  rw [map_sub,sub_sub_sub_comm]
  exact h.nrm.sub (h.normal h.fee)

lemma Holds.forward (h : p.Holds s) (i : p.Link q k) : q.Holds (k.script s) where
  outer := shift_top (narrow (k.formula h.outer) i.g) i.shell
  win := shift_top (narrow (k.formula h.win) i.f) i.nrm

end Post
end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
