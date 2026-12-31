module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Bow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Quiver
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rosette
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutter
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.BranchBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


lemma Clasp.pigment (c : Clasp S) (g : Detect.Gust c.act c.U)
    (chance : ∀ {P i z}, c.rel P i z → g.Chance i z P.star 1)
    [ColorAPI R] (br : Branch c.f) {D : Setting R} {α : Type} {k : D.Stone → α}
    (hk : Coded c.U k) : ∃ p, c.Pigment k p := by
  let h : Detect.Henna c.act c.U D α :=
    ⟨fun _ => k, hk.1.comp_continuous continuous_snd, fun _ => hk.2, fun _ _ _ _ => rfl⟩
  refine ⟨g.rosette h br.finiteMap.affine (ColorAPI.clear br c.act).colorable, ?_⟩
  intro T i z hr d u
  simp only [Detect.Gust.rosette,colors.read_write]
  have hx : g.Chance (i.map (𝟙 T.R)) z T.star 1 := by rw [Inspector.map_id]; exact chance hr
  rw [g.tint_color,g.col_eq _ _ hx,inv_one,MulOpposite.op_one,one_smul]

namespace Quiver
open Space Shape
variable {B : Set R.I} {l : ℕ} {Z : Space R.k}
  {f : Z ⟶ (S.arrow B).atlas l}
  {P : ((S.arrow B).gd l).Action f} {U : Subgroup (R.arrow B).JAll}
  (e : Detect P U)

def string : Clasp S where
  l := l
  Z := pb f (S.aim B l)
  f := pb.snd ..
  act := P.pull (S.aimMap B l)
  U := U.comap (R.aim B)
  rel _ i z := (S.forget le_top).app i.x = z.1.2 ∧ e.Seen (i.aim B) z.1.1 1

variable [Flicker (R.arrow B)]

def gust : Detect.Gust (string e).act (string e).U where
  Chance i z p j := e.Chance (i.aim B) z.1.1 p (R.aim B j)
  change h k := h.change k
  pull {_ _} {φ} {i z} {_ j} h :=
    Detect.Chance.pull (φ := φ) (x := i.aim B) (z := z.1.1) (j := R.aim B j) h
  smul h j := h.smul (R.aim B j)
  act h _ ha v hv _ := h.act (ha.aim B) ((S.aimMap B l).arr.app v)
    (congrArg (Actor.aim B) hv) _
  chance_cover := by
    rintro A i ⟨⟨z,y⟩,r⟩ h
    cases h
    obtain ⟨C,φ,J,q,c,k⟩ := e.chance_cover (x := i.aim B) (z := z) r.symm
    exact ⟨C,φ,R.fire B ∘ J,q,(Roster.continuous_fire B).comp c,
      fun p => by rw [Function.comp_apply,Roster.aim_fire]; exact k p⟩

open Topology

omit [Flicker (R.arrow B)] in
private lemma flex [Gutters R] {A : R.Alg} (x : S.atlas ⊤ A) (z : Z A)
    (hz : ((S.arrow B).forget le_top).app ((S.aim B _).app x) = f.app z) :
    ∃ (C : R.Alg) (_ : PerfectRing C R.p) (φ : A ⟶ C), IsQuotientMap (primeMap φ) ∧
      ∃ i : Inspector S C, i.x = (S.atlas ⊤).map φ x ∧
        e.Seen (i.aim B) (Z.map φ z) 1 := by
  obtain ⟨A',_,a,ha⟩ := exists_perfect_homeomorph R.p A
  obtain ⟨E,_,b,hb,i,hi⟩ := Gutters.cover ((S.atlas ⊤).map a x)
  rw [← Space.map_comp] at hi
  obtain ⟨C,_,d,hf,hs,u,hr,he⟩ := e.lift ((S.aim B _).app i.x) (Z.map (a ≫ b) z) (by
    rw [hi,Space.Hom.naturality,Space.Hom.naturality,hz,f.naturality])
  obtain ⟨j,hx,hj⟩ := Inspector.splice B (i.map d) u.inspector (by
    rw [Inspector.map_x,Space.Hom.naturality]; exact he.symm)
  refine ⟨C,‹_›,(a ≫ b) ≫ d,(ha.isQuotientMap.comp hb).comp (ffQuot hf hs),j, ?_, u, ?_, ?_⟩
  · rw [hx,Inspector.map_x,hi,← Space.map_comp]
  · rw [one_smul,hj]
  · rwa [Space.map_comp]

lemma string_bow [ColorAPI R] [Gutters R] (br : Branch f) : (string e).Bow := by
  have b : Branch (string e).f := br.pb_snd _
  have chance : ∀ {T i z}, (string e).rel T i z → (gust e).Chance i z T.star 1 :=
    fun h => h.2.chance _
  refine
    { branch := b
      low := fun h => h.1
      map := fun h φ => ⟨?_, h.2.map φ⟩
      act := ?_
      ratio := ?_
      cover := ?_
      chip := Clasp.pigment _ _ chance b }
  · rw [Inspector.map_x,Space.Hom.naturality,h.1]; rfl
  · intro T i z h a ha v hv e
    refine ⟨?_, h.2.act (ha.aim B) ((S.aimMap B l).arr.app v)
      (congrArg (Actor.aim B) hv) _⟩
    have ev : v = ⟨_,_,ha.lower le_top⟩ := Reframe.Arrow.ext (e.trans h.1.symm) hv
    subst v
    exact ha.forget_act le_top i.x
  · intro T i z j h k
    simpa using (gust e).change ((gust e).smul (chance h) j) (chance k)
  · rintro A x ⟨⟨z,y⟩,r⟩ hy
    cases hy
    obtain ⟨C,u,φ,q,i,hi,k⟩ := flex e x z r.symm
    refine ⟨C,u,φ,q,i,hi, ⟨?_, fun _ g => ⟨?_, k.map g⟩⟩⟩
    · rw [hi,Space.Hom.naturality]; rfl
    · rw [Inspector.map_x,hi,Space.Hom.naturality,Space.Hom.naturality]; rfl

end Quiver
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
