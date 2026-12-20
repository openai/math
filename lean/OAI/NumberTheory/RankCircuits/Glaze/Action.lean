module
-- OAI.NumberTheory.EllipticRank changes: station.
public import OAI.NumberTheory.RankCircuits.Glaze.Spiral
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
set_option synthInstance.maxSize 4096
namespace Scope
variable {z : Station} {p : z.Scope}

variable {o : Obs z.G} {A B : z.realGrid}

private lemma Tender.snap_add (a : p.Tender o A) (b : p.Tender o B) :
    p.Tender o (z.gloss (p.snap (A+B) - p.snap A - p.snap B)) := by
  obtain ⟨u,_,_,h⟩ := a; obtain ⟨v,_,_,g⟩ := b
  refine ⟨max u v + 1 + 1,by trop,by trop,?_⟩
  zstd z with h g
  exact h.err_add g _

private lemma Tender.snap_mul (a : p.Tender o A) (b : p.Tender o B) :
    ∃ u : ℝˢ, 0 ≤ u ∧ u ≺ₐ[o.q.v] p.pay ∧
      z.Scoped (hlog p.radix + u)
        (z.gloss (p.snap A * p.snap B - p.radix • p.snap (A*B))) := by
  obtain ⟨u,_,_,h⟩ := a; obtain ⟨v,_,_,g⟩ := b
  refine ⟨u+v+3,by trop,by trop,?_⟩
  rw [← add_assoc, ← add_assoc]
  have r := p.log_bounds.1
  zstd z with h g r
  exact h.err_mul g r

namespace Reads
variable (r : p.Reads o) (x : (z.V p.w).El o)

include r in
lemma add (a : p.Tender o A) (b : p.Tender o B) :
    p.project (A+B) x = p.project A x + p.project B x := by
  obtain ⟨_,nn,t,g⟩ := a.snap_add b
  have d := strut_over_same r g nn t (Zone.val_mem _ x)
  rw [strut_sub,strut_sub,act_sub_map, act_sub_map] at d
  apply r.project_eq (a.add b)
  convert (z.v _).add_mem d ((z.v _).add_mem (r.shot a x) (r.shot b x)) using 1
  erw [Zone.val_add]
  simp only [raise, act_add]
  abel

include r in
lemma mul (a : p.Tender o A) (b : p.Tender o B) :
    p.project (A*B) x = p.project A (p.project B x) := by
  apply r.project_eq (a.mul b)
  refine p.raise_restrict ((z.v _).sub_mem (snap_over r (a.mul b) (Zone.val_mem ..))
    (p.raise_mem p.width (Zone.val_mem ..))) ?_
  obtain ⟨_,nn,t,g⟩ := a.snap_mul b
  have d := strut_over_double r g nn t (Zone.val_mem _ x)
  have e := snap_over r a (r.shot b x)
  have f := p.raise_mem p.width (r.shot a (p.project B x))
  rw [strut_sub,strut_mul,strut_smul,act_sub_map,act_comp,act_comp] at d
  rw [act_sub,← p.raise_comm] at e
  convert (z.v _).sub_mem ((z.v _).add_mem e f) d using 1
  simp only [raise,act_sub]
  abel
include r in
lemma integral {M : z.intGrid} (a : p.Tender o (z.gloss M)) :
    (z.v _).val (p.project (z.gloss M) x) = z.C.act (z.strut M) ((z.v _).val x) := by
  have e : z.C.act (z.strut M) ((z.v _).val x) ∈ₕ z.v p.w := by
    obtain ⟨_,nn,t,g⟩ := a
    exact strut_over_same r g nn t (Zone.val_mem ..)
  suffices p.project (z.gloss M) x = (z.V _).view _ e by rw [this,val_view_V]
  apply r.project_eq a
  rw [show p.snap (z.gloss M) = p.radix • M by standardize; exact trim_int ..,
    strut_smul,act_comp, val_view_V,raise, sub_self]
  simp

end Reads

variable (p)

lemma project_one : p.project 1 = 1 := by
  classical
  have eq : z.gloss 1 = 1 := by
    zstd z
    exact map_one (Int.castRingHom ℝ).mapMatrix
  rw [← eq]
  ext x
  rw [← Zone.val_inj,p.readsTop.integral _ (by rw [eq]; exact Tender.one),
    strut_one,act_id,Hom.one_apply]

lemma project_zero : p.project 0 = 0 := by
  ext x
  have e := p.readsTop.add x Tender.zero Tender.zero
  rw [Hom.zero_apply]
  rwa [show (0:z.realGrid) + 0 = 0 by standardize; simp,
    left_eq_add] at e

lemma project_mul (a : p.Tender ⊤ A) (b : p.Tender ⊤ B) :
    p.project (A*B) = p.project A * p.project B := by
  ext x; rw [p.readsTop.mul x a b,Hom.mul_apply]

end Scope
end OAI.NumberTheory.RankCircuits.Square.Station
