module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Spool.Mount
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Extend

/-!
Price through a spool via the same masking sale
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}

open Machine
namespace Spool
variable {A : Shape} {V : Voice D} (P : Spool D s F)

lemma normalize (hs : D.Green s) {u v : ℝ} (h : v * len N F = u * D.S.total s) :
    v / D.S.total (n.pair s) * len N F = u / D.S.total n := by
  rw [Scene.total_pair D.scene, div_mul_eq_mul_div, h]
  exact mul_div_mul_right _ _ (D.jewel.positive hs).ne'

lemma bid_hang (v : V.Audible) (hn : D.Green n) (hs : D.Green s)
    (p : V.Air A) (hp : V.live p = true) (f : A.pos ↪ n.A.pos) (t : ℝ)
    (J : CutTilt (Sb (n.amb ⊗ₒ E ⊗ₒ F))) (h : J.Uses (D.Scope n))
    (h' : (J.refMap (P.hang n)).Uses (D.Scope (n.pair s))) :
    V.bid (n.pair s) p (f.trans (fstA ..)) t (J.refMap (P.hang n)) * len N F =
      V.bid n p f t J := by
  let k := t + D.cost n (V.col p) f
  let w := max (max k J.weightSum) 1
  obtain ⟨x,z⟩ := v.sale p k w hp (le_max_of_le_left (le_max_left ..))
    (lt_of_lt_of_le zero_lt_one (le_max_right ..))
  obtain ⟨K,rfl,l⟩ := Folio.lay J
  have lw : K.Fits w := l.mono (le_max_of_le_left (le_max_right ..))
  let g := f.trans (fstA n.A s.A)
  have cost : D.cost (n.pair s) (V.col p) g = D.cost n (V.col p) f := by
    unfold Arc.cost Meter.cov
    rw [D.L.fullCov_pair hn.pd hs.pd]; rfl
  rw [← Folio.fees_label, Folio.uses_fees] at h'
  have e := z.quote g _ (D.green_pair hn hs) h' (lw.label _)
  rw [Folio.fees_label, cost] at e
  rw [Folio.uses_fees] at h
  rw [show t = k - D.cost n (V.col p) f by simp [k],
    e, z.quote f _ hn h lw]
  apply normalize hs
  erw [← P.thread_run n (x.plug f), rk_thread]

def twist (m d : Machine D.P) (A : Shape) :
    ((m.pair d).plus A).Iso ((m.plus A).pair d) :=
  let e : ((m.pair d).plus A).A.pos ≃ ((m.plus A).pair d).A.pos :=
    ((Equiv.sumAssoc ..).trans ((Equiv.refl m.A.pos).sumCongr (Equiv.sumComm d.A.pos A.pos))).trans
    (Equiv.sumAssoc ..).symm
  ⟨e, (Ctx.Iso.relabelPair (shiftL (fstA m.A d.A) m.pins)
    (shiftL (sndA m.A d.A) d.pins)
    (Plug.plug ((fstA (m.pair d).A A).trans e.toEmbedding))).symm⟩

variable [PriceTheorem] [SurfaceTheorem]
lemma price {X Y} (hx : D.Legal m X) (hy : D.Legal d Y) {j : d.Emb s} (hj : D.At j Y)
    (v : V.Audible) (z : M.Rect m.A.pos Unit) (t : ℝ)
    (J : CutTilt (Rule m (E ⊗ₒ F))) (K : CutTilt (Rule (m.pair d) E))
    (h : J.Uses D.Formula) (h' : K.Uses D.Formula)
    (e : ∀ {n} (i : m.Emb n),
      K.refMap (fun U => U _ (i.pair j)) = J.refMap (fun T => P.hang n (T _ i))) :
    V.price (M.attach X 0 Y) (fromRows z 0) t K * len N F = V.price X z t J := by
  obtain ⟨p,hp,col⟩ := v.key
  obtain ⟨w,hw,n,i,hi⟩ := Voice.Audible.quote_exists hx z
  let u := twist m d .leaf
  have l := (hw.pair hy).restrict u.emb
  have a := (hi.pair hj).restrict (D.free_iso u)
  have eq : (M.attach (M.attach X z w) 0 Y).submatrix u.emb.a u.emb.a =
      M.attach (M.attach X 0 Y) (fromRows z 0) w := by
    refine Matrix.ext ?_
    rintro ((_ | _) | _) ((_ | _) | _) <;> first | rfl | exact star_zero M.Mat | exact (star_zero M.Mat).symm
  rw [eq] at l a
  rw [v.key_price col _ h' l a, v.key_price col _ h hw hi]
  let r := (Emb.plus m .leaf).trans i
  have er : (Emb.plus _ _).trans (u.emb.trans (i.pair j)) = r.pair j := by
    apply Emb.ext <;> rintro (_|_) <;> rfl
  have w' : (K.refMap (fun U => U _ (r.pair j))).Uses (D.Scope _) :=
    (CutTilt.uses_refMap ..).mpr (h'.mono (fun _ hu => hu.le ..))
  have g : _ = (J.refMap (fun T => T _ r)).refMap (P.hang n) :=
    (e r).trans (CutTilt.refMap_comp J (P.hang n) (fun T => T n r))
  unfold Voice.tune Voice.report
  rw [er, g]
  rw [g] at w'
  exact P.bid_hang v hi.green hj.green p hp ((sndA m.A _).trans i.a) t _
    ((CutTilt.uses_refMap ..).mpr (h.mono fun _ ht => ht.le ..)) w'

end Spool
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
