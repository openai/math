module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.RailTurn

/-! # Price after translating -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

namespace Rail
variable (r : Rail W R) {X Y : W.C}

lemma free (s : Spin X) (x : r.Page X) :
    r.price s.hom x (r.turn s x) = 0 :=
  Form.pole_eq_zero.mpr (x.val.integral_reframe_hom (r.gen.iso _))

lemma free_inv (s : Spin X) (x : r.Page X) :
    r.price s.inv (r.turn s x) x = 0 :=
  Form.pole_eq_zero.mpr (x.val.integral_reframe_inv (r.gen.iso _))

lemma source (f : Mor X Y) (s : Spin X) (x : r.Page X) (y : r.Page Y) :
    r.cost f (r.turn s x) y = r.cost (s.hom ≫ₐ f) x y := by
  refine congrArg ENNReal.toReal (le_antisymm ?_ ?_)
  · have h := r.price_seq s.inv (s.hom ≫ₐ f) (r.turn s x) x y
    rwa [← Mor.seq_assoc, s.inv_hom, Mor.aid_seq, free_inv, zero_add] at h
  · have h := r.price_seq s.hom f x (r.turn s x) y
    rwa [free, zero_add] at h

lemma target (f : Mor X Y) (s : Spin Y) (x : r.Page X) (y : r.Page Y) :
    r.cost f x (r.turn s y) = r.cost (f ≫ₐ s.inv) x y := by
  refine congrArg ENNReal.toReal (le_antisymm ?_ ?_)
  · have h := r.price_seq (f ≫ₐ s.inv) s.hom x y (r.turn s y)
    rwa [Mor.seq_assoc, s.inv_hom, Mor.seq_aid, free, add_zero] at h
  · have h := r.price_seq f s.inv x (r.turn s y) y
    rwa [free_inv, add_zero] at h

lemma turns {f : Mor X Y} (s : Spin X) (t : Spin Y)
    (h : s.hom ≫ₐ f = f ≫ₐ t.hom) (x : r.Page X) (y : r.Page Y) :
    r.cost f (r.turn s x) (r.turn t y) = r.cost f x y := by
  rw [source,target,h,Mor.seq_assoc,t.hom_inv,Mor.seq_aid]

lemma turn_gap [W.Laws] (s t : Spin X)
    (h : s.hom ≫ₐ t.hom = t.hom ≫ₐ s.hom) :
    (r.meter X).gap (r.base _) (r.turn t (r.base _)) (r.turn s (r.base _)) =
      slip s.toIsoA t.toIsoA := by
  have hi := (W.inverse _).rat t.rat
  have k : t.inv ≫ₐ s.hom = s.hom ≫ₐ t.inv := by
    calc
      _ = (t.inv ≫ₐ (s.hom ≫ₐ t.hom)) ≫ₐ t.inv := by
        rw [Mor.seq_assoc, Mor.seq_assoc, t.hom_inv, Mor.seq_aid]
      _ = _ := by rw [h, ← Mor.seq_assoc t.inv, t.inv_hom, Mor.aid_seq]
  rw [Meter.gap, ← aid_cost, ← aid_cost, ← aid_cost, source, target, source, target,
    Mor.seq_aid, Mor.aid_seq, ← k, r.base_cost s.rat, r.base_cost hi,
    r.base_cost (W.seq.rat hi s.rat), (W.inverse _).height t.rat]
  rfl

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
