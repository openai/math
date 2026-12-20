module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Specialization
public import OAI.NumberTheory.RankCircuits.XL.Reef.Hinge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

def shrink (u : Fˣ) : VariableChange F := ⟨u,0,0,0⟩

lemma shrink_eq (u : Fˣ) (E : WeierstrassCurve F) :
    shrink u • E = ⟨(u:F)⁻¹*E.a₁,(u:F)⁻¹^2*E.a₂,(u:F)⁻¹^3*E.a₃,
      (u:F)⁻¹^4*E.a₄,(u:F)⁻¹^6*E.a₆⟩ := by
  simp [shrink, variableChange_def]

namespace Lagoon

variable {k : Type*} [Field k] {v : Lagoon F k} {D : WeierstrassCurve k}
variable {P Q : Pt E} {P' Q' : Pt D} {n : ℕ}

open Pt

namespace Coast
variable (c : v.Coast E D)
include c

private lemma radius (hp : P ≠ 0) (hd : v.Disk P) :
    ∃ u : Fˣ, v.Res (u:F)⁻¹ 0 ∧ v.Res (P.x / (u:F)^2) 1 := by
  -- y/x works.
  have hx := hd hp
  have hx0 := v.huge_ne hx
  let a := E.a₁ + E.a₃*P.x⁻¹
  let b := E.a₂ + E.a₄*P.x⁻¹ + E.a₆*P.x⁻¹^2
  let r := P.y / P.x
  have eq : P.x = r^2 + a*r - b := by
    unfold r a b
    field_simp
    linear_combination -(eqn hp)
  have hi := (v.huge_inv hx).bdd
  have ha : v.Bdd a := c.a₁.bdd.add (c.a₃.bdd.mul hi)
  have hb : v.Bdd b := (c.a₂.bdd.add (c.a₄.bdd.mul hi)).add (c.a₆.bdd.mul (hi.pow 2))
  have hr : ¬v.Bdd r := by
    intro h; apply hx; rw [eq]; exact ((h.pow 2).add (ha.mul h)).sub hb
  have h0 := v.huge_ne hr
  have ht := v.huge_inv hr
  refine ⟨Units.mk0 r h0,ht,?_⟩
  change v.Res (P.x / r^2) 1
  have : P.x / r^2 = 1 + a*r⁻¹ - b*r⁻¹*r⁻¹ := by rw [eq]; field_simp
  rw [this]
  simpa using (v.one.add (ha.mul_small ht)).sub ((hb.mul ht.bdd).mul_small ht)

lemma spec_torsion (h : v.Spec P P') (ht : n • P = 0) : n • P' = 0 :=
  (c.spec_nsmul h n).unique (by rw [ht]; exact v.spec_zero)

lemma disk_torsion [E.IsElliptic] (hn : (n : k) ≠ 0) (ht : n • P = 0)
    (hd : v.Disk P) : P = 0 := by
  by_contra hp
  obtain ⟨u,hu,hx⟩ := c.radius hp hd
  let C : WeierstrassCurve k := ⟨0,0,0,0,0⟩
  have c' : v.Coast (shrink u • E) C := by
    rw [shrink_eq]
    refine ⟨hu.small_mul c.a₁.bdd,?_,?_,?_,?_⟩
    · simpa [C] using (hu.pow 2).mul c.a₂
    · simpa [C] using (hu.pow 3).mul c.a₃
    · simpa [C] using (hu.pow 4).mul c.a₄
    · simpa [C] using (hu.pow 6).mul c.a₆

  let P' := Pt.change (shrink u) rfl P
  have hx' : v.Res P'.x 1 := by
    unfold P'
    rw [x_change _ _ hp]
    simpa [shrink] using hx
  obtain ⟨b,hb⟩ := c'.y_bdd hx'.bdd
  have hw : v.Wet P' 1 b := ⟨by simpa [P'] using hp, hx', hb⟩

  have s : Hinge C := ⟨rfl,rfl,rfl⟩
  have ns := s.smooth (c'.equation_wet hw) one_ne_zero
  have hs : v.Spec P' (ofNS ns) := .inr ⟨ofNS_ne _, hw⟩
  have ht' := c'.spec_torsion hs (n := n) (by dsimp [P']; rw [← map_nsmul, ht, map_zero])
  exact ofNS_ne _ (s.cusp (α := 0) (by simp [Root,C]) (by simp [C]) hn ht')

lemma spec_inj [E.IsElliptic] (hn : (n : k) ≠ 0)
    (tp : n • P = 0) (tq : n • Q = 0) (hp : v.Spec P P') (hq : v.Spec Q P') : P = Q :=
  sub_eq_zero.mp (c.disk_torsion hn (by rw [smul_sub, tp, tq, sub_self])
    ((c.spec_sub hp hq).zero_iff.mp (sub_self _)))

variable [D.IsElliptic]

lemma reduce_inj (hn : (n : k) ≠ 0) (tp : n • P = 0) (tq : n • Q = 0)
    (h : c.reduce P = c.reduce Q) : P = Q := by
  let := c.elliptic
  exact c.spec_inj hn tp tq (c.spec_reduce P) (by rw [h]; exact c.spec_reduce Q)

lemma reduce_ne (hn : (n : k) ≠ 0) (tp : n • P = 0) (hp : P ≠ 0) : c.reduce P ≠ 0 :=
  fun h => hp (c.reduce_inj hn tp (smul_zero _) (by rw [map_zero,h]))

lemma reduce_xy (hn : (n : k) ≠ 0) (tp : n • P = 0) :
    v.Res P.x (c.reduce P).x ∧ v.Res P.y (c.reduce P).y := by
  by_cases hp : P = 0
  · simp only [hp,map_zero,x_zero,y_zero]; exact ⟨v.zero,v.zero⟩
  have hw := (c.spec_reduce P).wet (c.reduce_ne hn tp hp)
  exact ⟨hw.x,hw.y⟩

lemma reduce_map
    {L k' : Type*} [Field L] [Field k'] {B : WeierstrassCurve L} {B' : WeierstrassCurve k'}
    {w : Lagoon L k'} (d : w.Coast B B') [B'.IsElliptic]
    (f : F →+* L) (hf : E.map f = B) (g : k →+* k') (hg : D.map g = B')
    (hw : ∀ {x a}, v.Res x a → w.Res (f x) (g a)) (P : Pt E) :
    d.reduce (Pt.map f hf P) = Pt.map g hg (c.reduce P) :=
  (d.spec_reduce _).unique ((c.spec_reduce P).map f hf g hg hw)

end Coast
end Lagoon
end OAI.NumberTheory.RankCircuits.XL.Reef
