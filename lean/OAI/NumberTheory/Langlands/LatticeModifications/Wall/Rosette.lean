module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect.Henna
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.ReedAction
import OAI.NumberTheory.Langlands.AG.Affine

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}

lemma Scan.rain_ext {D : Setting R} {r : Reed S} {p q : Scan D r}
    (h : ∀ {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) d, p.pick x d = q.pick x d) :
    p = q := by
  cases p; cases q; congr
  funext A _ x d; exact h x d

namespace Detect
open Space Shape MulOpposite Topology

variable {A B : R.Alg} {l : ℕ} {Z : Space R.k} {f : Z ⟶ S.atlas l}
  {P : (S.gd l).Action f} {U : Subgroup R.JAll}
  (e : Detect P U)

namespace Gust

open Langlands

variable (r : Gust P U)
variable {D : Setting R} {α : Type} (c : Henna P U D α)

lemma tint_lc (hf : Affine f) (x : Inspector S A) :
    IsLocallyConstant (r.tint c x) := by
  obtain ⟨B,φ,i,sq⟩ := hf.exists_sq (ofPoint ((S.forget le_top).app x.x))
  let z := i.app (𝟙 B)
  have g : (S.atlas l).map φ ((S.forget le_top).app x.x) = f.app z :=
    (sq.w_app (𝟙 B)).symm
  have gz : (S.forget le_top).app (x.map φ).x = f.app z := by
    rw [Inspector.map_x, Space.Hom.naturality, g]
  refine (IsLocallyConstant.iff_eventually_eq ..).mpr fun d =>
    (r.col_lc c gz d).2.mono fun d' h => Coloring.ext rfl fun C ψ w hw _ p => ?_
  obtain ⟨a,ea,ea'⟩ := sq.exists_app w ψ hw.symm
  have ez : Z.map a z = w := (i.naturality a (𝟙 B)).symm.trans ea
  have eq : φ ≫ a = ψ := ea'
  clear ea ea'
  subst ψ
  subst w
  exact ((r.tint c x d').naturality φ a z g p).symm.trans
    ((h _).trans ((r.tint c x d).naturality φ a z g p))

lemma write_act {x : Inspector S A} {a : S.Actor ⊤ A} (hc : Colorable f) (ha : a.Fits 0)
    (v : (S.gd l).arr A) (hv : v.actor = Actor.lower le_top a) (d) (g) :
    (colors.action P α).act v (colors.write hc (r.tint c x d)) g =
      colors.write hc (r.tint c (ha.actInspector x) d) := by
  apply colors.read_injective
  have hs : (S.gd l).src.app v = (r.tint c x d).base :=
    g.trans (congrArg Coloring.base (colors.read_write ..))
  exact (colors.read_act ..).trans ((Coloring.act_congr P (colors.read_write ..)).trans
    ((r.tint_act c ha x d v hv hs).trans (colors.read_write ..).symm))

def rosette (hf : Affine f) (hc : Colorable f) : Scan D (Reed.colors P α) where
  pick x d := colors.write hc (r.tint c x d)
  base x d := by
    change (colors.read (colors.write ..)).base = _
    rw [colors.read_write,r.tint_base]
  map φ x d := by
    change (colors f α).map _ _ = _
    apply colors.read_injective
    rw [colors.read_map, colors.read_write, colors.read_write, r.tint_map]
  reframe x d a ha := r.write_act c hc ha _ rfl d rfl
  shift x d j := congrArg _ (r.tint_smul c j x d)
  lc x y := ((r.tint_lc c hf x).comp (colors.write hc)).isOpen_fiber y

end Gust
variable {D : Setting R} {α : Type} (c : Henna P U D α)
variable [Flicker R]

def Rose (p : Scan D (Reed.colors P α)) : Prop :=
  ∀ {A : R.Alg} [PerfectRing A R.p], IsField A → ∀ b z, e.rel b z →
    ∀ d h t, (colors.read (p.pick b.inspector d)).color (𝟙 A) z h t = c.stain (point z t) d

lemma rosette_rose (hf hc) : e.Rose c (e.gust.rosette c hf hc) := by
  intro A _ _ b z hz d h t
  simp only [Gust.rosette, colors.read_write]
  exact e.tint_match c b z hz d _ _

lemma rose_eq (p : Scan D (Reed.colors P α)) (hp : e.Rose c p)
    [PerfectRing A R.p] (x : Inspector S A) (d) :
    colors.read (p.pick x d) = e.gust.tint c x d := by
  have base : (colors.read (p.pick x d)).base = (S.forget le_top).app x.x := p.base x d
  refine Coloring.ext (base.trans (e.gust.tint_base ..).symm) fun B φ z h h' t => ?_
  have g : (S.forget le_top).app (x.map φ).x = f.app z := by
    rw [Inspector.map_x, Space.Hom.naturality, ← base,h]
  obtain ⟨j,hj⟩ := e.chance g t
  rw [e.gust.tint_color,e.gust.col_eq _ _ hj]
  obtain ⟨T,a,rfl,b,hb,hz⟩ := hj
  let d' := op j⁻¹ • d
  have hstage := hp T.isField b (Z.map a z) hz d'
  rw [← point_map]
  rw [(colors.read _).naturality]
  have red : op j • d' = d := by unfold d'; rw [←mul_smul,←op_mul,inv_mul_cancel,op_one,one_smul]
  have map : (colors f α).map (φ ≫ a) (p.pick x d) = p.pick (x.map (φ ≫ a)) d :=
    p.map _ x d
  rw [hb,← x.map_comp,p.shift,red,← map,colors.read_map] at hstage
  specialize hstage (by
    rw [Space.map_id]
    change (S.atlas l).map (φ ≫ a) _ = _
    rw [Space.map_comp,h,f.naturality]) T.star
  exact hstage

lemma rose_unique (hf : Affine f) (hc : Colorable f) : ∃! p, e.Rose c p :=
  ⟨e.gust.rosette c hf hc, e.rosette_rose c hf hc, fun p hp => Scan.rain_ext fun x d =>
    colors.read_injective ((e.rose_eq c p hp x d).trans (colors.read_write ..).symm)⟩

end Detect
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
