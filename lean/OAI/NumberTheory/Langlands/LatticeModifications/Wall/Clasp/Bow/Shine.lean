module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cameo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}

namespace Clasp
open Space Shape MulOpposite

variable [Gutters R] {c : Clasp S} {D : Setting R} {O : Screen D S}
    {e : (O.level : ℕ∞) ≤ c.l} {δ : D.Stone}
    {P Q : Prism R.k}

namespace Bow
variable (h : c.Bow) (diag : OpenImm (diagonal O.spBase))


omit [Gutters R] in
private lemma over {A : R.Alg} [PerfectRing A R.p] {y : c.markedSpace O e A}
    {i : Inspector S A} (r : rainfloor i.x = c.f.app y.1.2) (d) :
    O.spBase.app (O.reading.pick i d) = O.spBase.app y.1.1 :=
  (O.reading.base i d).trans ((S.forget_forget i.x le_top e).symm.trans
    ((congrArg _ r).trans y.2.symm))

private def tip (h : c.Bow) : Scan.Filtertip c.f c.U where
  ok := c.rel
  map p φ := h.map p φ
  ratio a b := h.ratio a b
  cover x w r := by
    obtain ⟨B,u,φ,q,i,hi,k⟩ := h.cover x w r
    exact ⟨B,u,φ,q,i,hi,k.rel⟩

include h diag

/-- Given a geometric PB point on the locus, any compatible inspector on the
same point instead also witnesses membership (with a possibly changed label). -/
lemma shines {y : c.markedSpace O e P.R} (m : point y P.star ∈ c.locus O e δ)
    {i} (r : c.rel P i y.1.2) :
    ∃ d, Cohue c.U d δ ∧ O.reading.pick i d = y.1.1 := by
  obtain ⟨Q,w,j,d,s,eq⟩ := m
  obtain ⟨T,φ,g,e'⟩ := Q.common P w y eq
  have ew : c.Z.map φ w.1.2 = c.Z.map g y.1.2 := congrArg (fun v => v.1.2) e'
  have eo : O.sp.map φ w.1.1 = O.sp.map g y.1.1 := congrArg (fun v => v.1.1) e'
  have r₁ := ew ▸ h.map s.rel φ
  have r₂ := h.map r g
  obtain ⟨k,m,match'⟩ := O.reading.scan.orbit_filtertip diag (tip h) e
    T _ _ _ (h.low r₁) (h.low r₂) r₁ r₂
  refine ⟨k • d,s.hue.shift m, Clear.reflects_beam diag g (over (h.low r) _) ?_⟩
  rw [O.reading.map,← eo,← s.pick,O.reading.map]
  exact (match' d).symm

lemma isOpen_locus : IsOpen (c.locus O e δ) := by
  rw [pt_isOpen]
  intro A x
  obtain ⟨u,hu⟩ := Gutters.rise (c.f.app x.1.2)
  obtain ⟨B,_,φ,q,i,-,b⟩ := h.cover u _ hu
  apply q.isOpen_preimage.mp
  let y := (c.markedSpace ..).map φ x
  have ey : primeMap φ ⁻¹' (point x ⁻¹' c.locus O e δ) = point y ⁻¹' c.locus O e δ := by
    ext; simp only [Set.mem_preimage,y,point_map]
  rw [ey]
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨P,g,rfl⟩ := Prism.of_prime p
  have m : point ((c.markedSpace ..).map g y) P.star ∈ c.locus O e δ := by rw [point_map]; exact hp
  obtain ⟨d,hd,t⟩ := h.shines diag m (b.rel P g)
  obtain ⟨V,hV,E⟩ := Clear.exists_open diag _ _ (over (y := y) b.low d)
  refine ⟨V,?_,hV,(E P g).mpr (by rw [O.reading.map]; exact t)⟩
  intro p hp
  obtain ⟨Q,a,rfl⟩ := Prism.of_prime p
  have v := (E Q a).mp hp
  rw [O.reading.map] at v
  have w := b.rel Q a
  exact ⟨Q,(c.markedSpace ..).map a y,_,d,⟨h.low w,w,hd,v⟩,point_map ..⟩

lemma taut (e : (O.level : ℕ∞) ≤ c.l) (cameo : c.Cameo O) : c.Taut O e where
  isOpen _ := h.isOpen_locus diag
  stable := by
    intro δ A y w v ha hw₁ k hw₂ t m
    obtain ⟨u,hu⟩ := Gutters.rise (c.f.app y.1.2)
    obtain ⟨B,_,g,q,j,-,b⟩ := h.cover u _ hu
    obtain ⟨p,rfl⟩ := q.surjective t
    obtain ⟨P,a,rfl⟩ := Prism.of_prime p
    let φ := g ≫ a
    let i := j.map a
    have hr : c.rel P i (c.Z.map φ y.1.2) := by
      unfold φ; rw [Space.map_comp]; exact b.rel P a
    have m' : point ((c.markedSpace ..).map φ y) P.star ∈ c.locus O e δ := by rw [point_map]; exact m
    obtain ⟨d,hd,hit⟩ := h.shines diag m' hr
    change O.reading.pick i d = O.sp.map φ y.1.1 at hit
    let r := (S.gd c.l).arr.map φ v
    obtain ⟨g,hg,eg⟩ := S.climbActor le_top r.fits
    have r₂ : c.rel P (hg.actInspector i) (c.Z.map φ w.1.2) := by
      rw [← hw₂, ← c.act.act_map]
      exact h.act hr hg r eg.symm _
    refine ⟨P,(c.markedSpace ..).map φ w,_,d,⟨h.low r₂,r₂,hd,?_⟩,point_map ..⟩
    erw [← O.reading.reframe]
    change _ = O.sp.map φ w.1.1
    rw [← hw₁,O.spAct.map_act]
    apply O.spAct.act_congr _ hit
    rw [← Actor.lower_map]
    change _ = Actor.lower e r.actor
    rw [← eg,Actor.lower_lower]
  near := by
    intro δ
    obtain ⟨w,p,q⟩ := cameo.near δ
    refine ⟨w.s,w.clop,p,w.fixed,?_⟩
    intro δ' p'
    have M {P y i d} (s : c.Spark O e δ' P y i d) :
        ∃ d', c.Spark O e δ P y i d' := by
      obtain ⟨d',hd,t⟩ := q d ((s.hue.mem w).mpr p') P s.rel
      exact ⟨d',s.low,s.rel,hd,t.trans s.pick⟩
    constructor
    · rintro _ ⟨P,y,i,d,s,rfl⟩
      obtain ⟨d',s'⟩ := M s
      exact ⟨P,y,i,d',s',rfl⟩
    · rintro B _ ⟨P,y,i,d,s,rfl,t⟩
      obtain ⟨d',s'⟩ := M s
      exact ⟨P,y,i,d',s',rfl,t⟩

end Bow
end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
