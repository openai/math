module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Nozzle.Nozzles

/-!
# Canvas nozzle inclusions on width-one test groups

Think of X as the generalized points of the horizontal page at a width,
`Locus p s` as those in the image of projector p, supported in the
thermal prefix of width s.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Nozzle

open PageMatrix

variable {C : Canvas} {R X : Type} [Ring R] [AddCommGroup X]

/-- The relevant properties of temperature prefixes. Clipped at both
ends. Only values at nonnegative indices matter. -/
structure Front (C : Canvas) (R X : Type) [Ring R] [AddCommGroup X] where
  pre : ℝ → AddSubgroup X
  mono : Monotone pre
  act : Matrix C.I C.I R →+* AddMonoid.End X
  stable : ∀ p {s} {x : X}, x ∈ pre s → act p x ∈ pre s

namespace Front

variable (F : Front C R X)

def Locus (p : Matrix C.I C.I R) (s : ℝ) (x : X) : Prop :=
  x ∈ F.pre s ∧ F.act p x = x

lemma act_mul (p e : Matrix C.I C.I R) (x : X) :
    F.act (p*e) x = F.act p (F.act e x) := by rw [map_mul]; rfl

lemma act_add (p e : Matrix C.I C.I R) (x : X) :
    F.act (p+e) x = F.act p x + F.act e x := by rw [map_add]; rfl

lemma via {p e : Matrix C.I C.I R} (h : p * e = e)
    {s x} (hx : F.Locus e s x) : F.Locus p s x :=
  ⟨hx.1, calc
    F.act p x = F.act p (F.act e x) := by rw [hx.2]
    _ = x := by rw [← act_mul, h,hx.2]⟩

/-- Same stencil on width-one prefix. -/
def Fits (P Q : Matrix C.Tags C.Tags R) : Prop :=
  ∀ x ∈ F.pre 1, F.act (stencilProj C P) x = F.act (stencilProj C Q) x

variable {P Q : Matrix C.Tags C.Tags R} {x : X}

lemma locus_iff (h : F.Fits P Q) :
    F.Locus (stencilProj C P) 1 x ↔ F.Locus (stencilProj C Q) 1 x := by
  unfold Locus
  exact and_congr_right (fun hx ↦ by rw [h x hx])

section Left

variable {c : Matrix C.Tags Unit R} {T : (Matrix C.Tags C.Tags R)ˣ}
  (h : F.Fits P (c * prj (R := R) (cell (0 : C.Tags)) * (T : Matrix C.Tags C.Tags R)))
include h

lemma low (hx : F.Locus (tailProj C T) 1 x) : F.Locus (stencilProj C P) 1 x := by
  rw [F.locus_iff h]
  refine F.via ?_ hx
  have a : Apart (cell (0 : C.Tags)) (Fin.succEmb C.m) := by simp [Apart,Ne.symm]
  rw [stencilProj,tailProj,add_mul,zone_box,box_eq',paste_mul]
  simp only [zone,Matrix.mul_assoc,Units.mul_inv_cancel_left,
    a.prj_inc_assoc,Matrix.mul_zero,paste_zero,add_zero]

lemma high (hx : F.Locus (stencilProj C P) 1 x)
    {r : Matrix Unit C.Tags R} (hc : r*c = 1) :
    F.Locus (zone C.auxIn + box C.auxTag (c*r)) 1 x := by
  rw [F.locus_iff h] at hx
  refine F.via ?_ hx
  rw [stencilProj,zone_eq,box_eq',box_eq',add_mul,mul_add,mul_add,paste_mul,paste_mul,
      (apart C).paste_mul,(apart C).symm.paste_mul,
      Matrix.mul_assoc c r,Matrix.mul_assoc c,
      ← Matrix.mul_assoc r,hc,Matrix.one_mul,Matrix.one_mul,add_zero,zero_add]

end Left

/-- Thermal pitch for one zone action. -/
def Pitch (Z : Matrix C.Tags C.Tags R) (k : ℝ) : Prop :=
  ∀ x, F.Locus (zone C.auxIn) 1 x →
    F.act (box C.auxIn Z) x ∈ F.pre (1-k) ∧
    (F.act (box C.auxIn Z) x = 0 ↔ x ∈ F.pre k)

section Right

variable {k : ℝ} {Z : Matrix C.Tags C.Tags R} {U : (Matrix C.Tags C.Tags R)ˣ}
  (h : F.Fits P ((U : Matrix C.Tags C.Tags R)*Z))
  (hp : F.Pitch Z k)
include hp

private lemma vanishes_iff (hx : F.Locus (zone C.auxIn) 1 x) :
    F.act (paste C.auxTag C.auxIn ((U : Matrix C.Tags C.Tags R)*Z)) x = 0 ↔ x ∈ F.pre k := by
  rw [← (hp x hx).2,box_eq']
  constructor
  · intro hx'
    rw [← U.inv_mul_cancel_left Z, ← paste_mul _ C.auxTag, act_mul,hx',map_zero]
  · intro hx'
    rw [← paste_mul _ C.auxIn,act_mul,hx',map_zero]

include h

lemma meet (hk : k ≤ 1) {D : ℝ} (hD : k ≤ D) :
    F.Locus (stencilProj C P) 1 x ∧ F.Locus (zone C.auxIn) D x ↔ F.Locus (zone C.auxIn) k x := by
  rw [F.locus_iff h]
  unfold Locus
  rw [stencilProj,F.act_add]
  constructor
  · rintro ⟨⟨hx,e⟩,_,p⟩
    rw [p] at e
    exact ⟨(F.vanishes_iff hp ⟨hx,p⟩).mp (add_eq_left.mp e),p⟩
  · rintro ⟨hx,p⟩
    have hx' := F.mono hk hx
    rw [p,(F.vanishes_iff (U := U) hp ⟨hx',p⟩).mpr hx,add_zero]
    exact ⟨⟨hx',rfl⟩, F.mono hD hx,rfl⟩

lemma parts (hx : F.Locus (stencilProj C P) 1 x) :
    ∃ y z, F.Locus (zone C.auxIn) 1 y ∧ F.Locus (zone C.auxTag) (1-k) z ∧ y+z = x := by
  rw [F.locus_iff h] at hx
  obtain ⟨hx,e⟩ := hx
  rw [stencilProj,F.act_add] at e
  have i : F.Locus (zone C.auxIn) 1 (F.act (zone C.auxIn) x) :=
    ⟨F.stable _ hx, by rw [← act_mul,(zone_idem _).eq]⟩
  refine ⟨_,_,i,⟨?_,?_⟩,e⟩
  · have p := (hp _ i).1
    rw [← act_mul,box_zone,box_eq'] at p
    rw [← paste_mul _ C.auxIn,act_mul]
    exact F.stable _ p
  · rw [← act_mul,zone_eq,box_eq',paste_mul,one_mul]

end Right

end Front

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Nozzle
