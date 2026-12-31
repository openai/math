module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Station

/-!
# Star connections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

variable {G : Ac.{0}} [Abel G] [Space G] {X : G} {n : Type} [Fintype n]
    [Division] [TorsionData] [Phases]
variable {I J : Type} [Fintype I] [Fintype J]

namespace Station

variable {b : Bundle n X} (s : Station b I J)

abbrev gauge (r : Batch I J) := s.gear.sleeve (move s.L r)
abbrev piP (j) := (s.left j).inc (s.pos j).panel s.A
abbrev piJ (k) := (s.right k).inc (s.neg k).panel s.A
abbrev tau (k) := (s.test k).test (s.neg k).panel s.A

def liftP (j) := s.piP j ≫ₐ (s.gauge (s.pos j)).hom
def liftJ (k) := s.piJ k ≫ₐ (s.gauge (s.neg k)).hom
def downJ (k) := (s.gauge (s.neg k)).inv ≫ₐ s.tau k

abbrev edge := edgeMap s.cfg s.B₀ (Space.scalar X)

def spokes : Spokes s.gear.T s.A s.cfg s.B 0 (mp s.L) :=
  Classical.choice (s.gear.stars.spokes s.ok 0 (mp s.L))

lemma connect [PhaseLaws] {j k} (h : Reactor.Edge j k) :
    s.spokes.fromPos j ≫ₐ s.spokes.toNeg k =
    s.liftP j ≫ₐ s.edge j k ≫ₐ s.downJ k := by
  have g := s.gear.move_flow s.L s.B₀ (s.pos j) (s.neg k)
  change (s.gauge _).hom ≫ₐ s.edge j k =
    wireMap _ _ (_ + toll s.L b.T) _ _ _ ≫ₐ (s.gauge _).hom at g
  rw [← s.formula] at g
  rw [liftP,downJ,Mor.seq_assoc,← Mor.seq_assoc (s.gauge _).hom,g,
    Mor.seq_assoc, ← Mor.seq_assoc (s.gauge _).hom,IsoA.hom_inv,Mor.aid_seq]
  exact s.spokes.comm j k h

lemma liftP_monic (j) : (s.liftP j).Monic :=
  (s.gear.shortStripe (s.entersP j)).1.seq (IsoA.hom_monic _)

lemma shortJ (k) : (s.piJ k).Monic ∧ (s.tau k).Epic ∧ (s.piJ k).range = (s.tau k).ker := by
  have h := s.gear.shortStripe (s.entersJ k)
  rwa [s.comp_right] at h

lemma liftJ_monic (k) : (s.liftJ k).Monic := (s.shortJ k).1.seq (IsoA.hom_monic _)

lemma downJ_epic (k) : (s.downJ k).Epic :=
  (IsoA.inv_epic _).seq (s.shortJ k).2.1

variable [Measured G]

omit [Space G] [Division] [TorsionData] [Phases] in
lemma sharp : Sharp G := by
  intro Y U V le h
  by_contra ne
  exact ((len_faithful G).sb_strictMono Y (lt_of_le_of_ne le ne)).ne (h _)

variable [TorsionLaws] [UnaryLaws]

lemma rangeP (j) : (s.liftP j).range = s.P j :=
  (s.gear.load (s.entersP j) sharp).symm

lemma rangeJ (k) : (s.liftJ k).range = s.Jcut k :=
  (s.gear.load (s.entersJ k) sharp).symm

lemma kerJ (k) : (s.downJ k).ker = s.Jcut k := by
  rw [← s.rangeJ,downJ,liftJ,Mor.range_seq,(s.shortJ k).2.2,Mor.ker_seq]
  let a := s.gauge (s.neg k)
  ext x
  change a.inv x ∈ (s.tau k).ker ↔ _
  constructor
  · intro h
    exact ⟨a.inv x,h,by simp [show s.gauge (s.neg k) = a from rfl]⟩
  · rintro ⟨y,hy,rfl⟩
    simpa [a]
end Station

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
