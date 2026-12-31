module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
import OAI.NumberTheory.Langlands.Euler.Chain
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportUtil

/-!
# Rewriting scripts in richer desk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Desk

open Collapse Lab

@[ext] structure Hom (P Q : Desk) where
  route : Route P.ι Q.ι
  depth : P.E →+ Q.E
  top : Dom Q.top (depth P.top)
  v (d) : Q.v (depth d) = route.vec (P.v d)
  apart {d e} : P.apart d e → Q.apart (depth d) (depth e)
  triv {d h} : P.trivialOn d h → Q.trivialOn (depth d) (route.vec h)

namespace Hom
variable {P Q R : Desk} (f : Hom P Q)

def poly : P.Poly →ₐ[ℂ] Q.Poly := Euler.pushDir f.route.lin

@[simp] lemma poly_deriv (h) : f.poly (P.deriv h) = Q.deriv (f.route.vec h) := by
  rw [deriv, deriv, poly, Euler.pushDir_dir, f.route.real]

def script (s : P.Script) : Q.Script :=
  s.map fun p => (f.depth p.1, f.poly p.2)

lemma mem_script {s d a} :
    (d,a) ∈ f.script s ↔ ∃ e b, (e,b) ∈ s ∧ f.depth e = d ∧ f.poly b = a := by
  simp [script]

lemma dom {d e} : Dom d e → Dom (f.depth d) (f.depth e) :=
  fun ⟨n,x,h⟩ => ⟨n,f.depth x,by rw [← map_add, h, map_nsmul]⟩

@[simps] def id (P : Desk) : Hom P P where
  route := .id _
  depth := .id _
  top := Dom.refl _
  v _ := rfl
  apart h := h
  triv h := h

@[simps] def comp (g : Hom Q R) (f : Hom P Q) : Hom P R where
  route := g.route.comp f.route
  depth := g.depth.comp f.depth
  top := g.top.trans (g.dom f.top)
  v d := (g.v _).trans (congrArg g.route.vec (f.v d))
  apart h := g.apart (f.apart h)
  triv h := g.triv (f.triv h)

@[simp] lemma poly_id : (id P).poly = .id _ _ := Euler.pushDir_id

lemma poly_comp (g : Hom Q R) (f : Hom P Q) (a) :
    (g.comp f).poly a = g.poly (f.poly a) :=
  Euler.pushDir_comp ..

@[simp] lemma script_id (s) : (id P).script s = s := by
  simp [script]

lemma script_comp (g : Hom Q R) (f : Hom P Q) (s) :
    (g.comp f).script s = g.script (f.script s) := by
  simp [script, poly_comp, Function.comp_def]

lemma jump {r : List P.E} {d e} : (∃ g ∈ r, Dom g (d + e)) →
    ∃ g ∈ r.map f.depth, Dom g (f.depth d + f.depth e) :=
  fun ⟨_,hg,h⟩ => ⟨_,List.mem_map_of_mem hg,by rw [← map_add]; exact f.dom h⟩

lemma zeroOn {r a} (h : P.ZeroOn r a) : Q.ZeroOn (r.map f.depth) (f.poly a) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | add _ _ u v => rw [map_add]; exact .add u v
  | mul _ _ u => rw [map_mul]; exact .mul u _
  | line h => rw [poly_deriv]; exact .line (f.triv h)
  | empty => rw [List.map_cons,map_zero]; exact .empty _
  | apart h => exact .apart (f.apart h) _
  | mono i _ u =>
    refine .mono (fun d hd => ?_) u
    obtain ⟨_,h,rfl⟩ := List.mem_map.mp hd
    obtain ⟨_,h',k⟩ := i _ h
    exact ⟨_,List.mem_map_of_mem h',f.dom k⟩
  | cover h _ _ u v => exact .cover (f.jump h) u v
  | factor _ u => rw [map_mul, poly_deriv, ← f.v]; exact .factor u

lemma agree {s t} (h : P.Agree s t) : Q.Agree (f.script s) (f.script t) := by
  intro _ _ _ _ hs ht
  obtain ⟨_,_,u,rfl,rfl⟩ := f.mem_script.mp hs
  obtain ⟨_,_,v,rfl,rfl⟩ := f.mem_script.mp ht
  rw [← map_sub]
  exact f.zeroOn (h u v)

lemma sound {s} (h : P.Sound s) : Q.Sound (f.script s) :=
  ⟨f.top.trans (by
    simpa [map_list_sum, Function.comp_def, script] using f.dom h.cover),
   fun hs hs' => f.agree (fun _ _ _ _ u v => h.overlap u v) hs hs'⟩

lemma blend {s t z w} (h : P.Blend s t z w) :
    Q.Blend (f.script s) (f.script t) z (f.script w) := by
  intro _ _ _ _ _ _ hs ht hw
  obtain ⟨_,_,u,rfl,rfl⟩ := f.mem_script.mp hs
  obtain ⟨_,_,v,rfl,rfl⟩ := f.mem_script.mp ht
  obtain ⟨_,_,k,rfl,rfl⟩ := f.mem_script.mp hw
  rw [← map_smul, ← map_add, ← map_sub]
  exact f.zeroOn (h u v k)

lemma formula {s r a} (h : P.Formula s r a) :
    Q.Formula (f.script s) (r.map f.depth) (f.poly a) := by
  intro _ _ hs
  obtain ⟨_,_,u,rfl,rfl⟩ := f.mem_script.mp hs
  rw [← map_sub]
  exact f.zeroOn (h u)

lemma cost {j c a} {free free'} (hf : Set.MapsTo f.route.vec free free')
    (h : Cost free j a c) : Cost free' j (f.poly a) c := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | one => rw [map_one]; exact .one
  | step _ u i => rw [map_mul, ← deriv, f.poly_deriv]; exact .step i (hf u)
  | add _ _ i k => rw [map_add]; exact .add i k
  | smul _ _ i => rw [map_smul]; exact .smul i _
  | mono _ u i => exact .mono i u

lemma budget {s j c pay r free dep pay' free'}
    (h : P.Budget s j c pay r free dep) (hp : Set.MapsTo f.depth pay pay')
    (hf : Set.MapsTo f.route.vec free free') :
    Q.Budget (f.script s) j c pay' (r.map f.depth) free' dep := by
  induction h generalizing free' with
  | leaf h e => exact .leaf (f.cost hf h) (f.formula e)
  | cover h _ _ i k => exact .cover (f.jump h) (i hf) (k hf)
  | spend h _ _ i k =>
    refine .spend (hp h) (i hf) (k ?_)
    rw [f.v]
    exact hf.insert _

end Hom
end OAI.NumberTheory.Langlands.LatticeModifications.Desk
