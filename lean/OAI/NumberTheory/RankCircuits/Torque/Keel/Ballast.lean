/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Heading
public import OAI.NumberTheory.RankCircuits.Assembly.Post

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (u v w : V.Aut)

/-- Undo a pair of transports. -/
def returner : (V ×ₕ V).Aut where
  hom := u.symm.hom.prod v.symm.hom
  bijective := by
    apply Hom.bijective_of_inverse (u.hom.prod v.hom) <;> intro x <;> simp

lemma return_graph :
    returner u v • w.graph.flag = (v⁻¹ * w * u).graph.flag := by
  have e : (returner u v).image w.graph = (v⁻¹ * w * u).graph := by
    ext x
    rw [← (returner u v).apply_symm_apply x]
    generalize (returner u v).symm x = y
    rw [Iso.apply_mem_image,Hom.mem_graph,Hom.mem_graph]
    rw [Iso.mul_apply,Iso.mul_apply]
    change _ ↔ v.symm (w (u (((u.symm.hom.prod v.symm.hom) y).fst))) =
      ((u.symm.hom.prod v.symm.hom) y).snd
    simp
  ext t : 1
  rw [Flag.smul_eq,Iso.cut_move,Sub.cut_flag,Sub.cut_flag]
  split_ifs <;> simp [e]


lemma fog_all {X Y : V.Flag} (h : Fog 2 X Y) {k} (m : k ≼ 1) :
    X.unitPt.gap Y.unitPt k ≺ 1 := by
  rcases le_total k 1 with e|e
  · xtrop only [h,X.unitPt.gap_mono Y.unitPt e]
  · have u := X.unitPt.gap_mul Y.unitPt 1 e
    rw [mul_one] at u
    xtrop only [h,m,u]

lemma rotate {X Y L R : V.Flag} {e : ℝ}
    (l : Capped ((u • X).nd₁ L) (e/2))
    (r : Capped ((v • Y).nd₁ R) (e/2))
    (f : Fog 2 (w • L) R)
    {k} (m : k ≼ 1) :
    Capped ((V.unitView.act (v⁻¹ * w * u) X.unitPt).gap Y.unitPt k) e := by
  let X' := v⁻¹ • w • u • X
  let L' := v⁻¹ • w • L
  let R' := v⁻¹ • R
  have a : Capped (X'.unitPt.gap L'.unitPt k) (e/2) := by
    apply Capped.down _ (.of_le (X'.unitPt.gap_le_d₁ L'.unitPt k))
    change Capped (X'.nd₁ L') _
    rwa [act_nd₁,act_nd₁]
  have b : Capped (R'.unitPt.gap Y.unitPt k) (e/2) := by
    apply Capped.down _ (.of_le (R'.unitPt.gap_le_d₁ Y.unitPt k))
    change Capped ((v⁻¹ • R).nd₁ Y) _
    rwa [← act_nd₁ v, smul_inv_smul,Flag.nd₁_comm]

  rw [← unit_smul,mul_smul,mul_smul]
  have c : L'.unitPt.gap R'.unitPt k ≺ 1 := fog_all (f.smul _) m
  have d := a.add b
  rw [add_halves] at d
  change Capped (X'.unitPt.gap Y.unitPt k) e
  xtrop only [d,c,X'.unitPt.gap_triangle L'.unitPt Y.unitPt k,
    L'.unitPt.gap_triangle R'.unitPt Y.unitPt k]


variable [PlaceAPI]
  [SQ.Passage] [SQ.PassagePlus] {z : Archive} [Keeps z]
  {s : Slot} {m : ℕˢ} {D : Rotor z.Spect m} (g : Fly z s D)
  (T : Torch z)
local notation "A" => z.torque.body s 0
open scoped Square.CastFees

include g

lemma Fly.gauge
    {X Y L R : (z.main.X s).Flag} {e a b : ℝ}
    {u v : (z.main.X s).Aut} {c d : ℝˢ}
    (l : Capped ((u • X).nd₁ L) (e/2))
    (r : Capped ((v • Y).nd₁ R) (e/2))
    (f : Fog 2 (D.hook T s • L) R)
    (j : s.self ≺ s.mu) (k : D.bill ≺ s.a)
    (fr : z.main.Freight s u.hom (c * s.mu)) (ca : HasSt c a)
    (gs : z.main.Freight s v.hom (d * s.mu)) (db : HasSt d b) :
    Gauge A X.unitPt Y.unitPt e (a+b) := by
  let Z := g.packet T
  have zp : Z.Within 0 1 := (g.toll T).within
  let h := returner u v
  intro t p
  refine ⟨v⁻¹ * D.hook T s * u,h • Z,
    rotate u v _ l r f (by rtrop only), zp.move _,?_,?_⟩
  · rw [← return_graph]
    have o := ((g.flies T).act h).err
    rw [HX.Obj.volume_pair (g.ready.mass z)] at o
    unfold Z
    xtrop +zetaDelta only [o]

  · have pc : (A ×ᵥ A).Budget z.main.u (A ×ᵥ A) h.hom ((c+d)*s.mu) := by
      rw [add_mul]
      exact (fr.inverse.sq z.torque z.main.u.mod_zero z.torque.ready_coat).prod
        (gs.inverse.sq z.torque z.main.u.mod_zero z.torque.ready_coat)
    have m := (A ×ᵥ A).dg_move (A ×ᵥ A) h zp zero_le_one
    rw [← Flag.smul_eq] at m
    simp only [Scale.res_zero,Scale.res_one,sub_zero,one_mul,zero_mul] at m
    have w : (A ×ᵥ A).height Z ≺ 1 := g.duty_free T j k
    unfold Curve.Bundle.height at w
    rw [HX.Obj.volume_pair (g.ready.mass z),g.ready.cold_volume z] at w
    rw [Capped,g.ready.cold_volume z]
    have p : -(A ×ᵥ A).dg (h • Z) ≤ₐ[z.main.G.res z.main.u.v]
        -(A ×ᵥ A).dg Z + z.main.G.res ((c+d)*s.mu) := by
      xrtrop only [m,pc,ca.add db,g.ready.good]
    have f : -(A ×ᵥ A).dg Z / z.main.G.res s.mu ≺ 1 := by xtrop only [w]
    rw [Scale.res_mul (by xrtrop only [ca.add db]) (by xrtrop only [g.ready.good])] at p
    have eq : HasSt (z.main.G.res (c+d)) (a+b) := by xrtrop only [ca.add db]
    have m₀ : 0 < z.main.G.res s.mu ∧
        1 ≼ₐ[z.main.G.res z.main.u.v] z.main.G.res s.mu := by xrtrop only [g.ready.good]
    xtrop +cash -triggers only [p,f,eq,m₀]
