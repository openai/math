module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ.SSQSlice
public import OAI.NumberTheory.Langlands.ShortExactA.Three

/-! # Direct sums of strict presentations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq

open scoped Ac

variable {C : Ac} [Abel C]
variable {M X Y M' X' Y' : C} {i : Mor M X} {p : Mor M Y} {i' : Mor M' X'} {p' : Mor M' Y'}

lemma prod_span {f g hi hp hi' hp' hf hg} (h : f = bip.map i i') (k : g = bip.map p p') :
    (span i p hi hp).prod (span i' p' hi' hp') = span f g hf hg := by
  subst f g
  ext x y
  simp only [prod_has, span_has]
  constructor
  · rintro ⟨⟨a,h,k⟩,b,h',k'⟩
    exact ⟨bip.pair a b, by simp [h,k,h',k']⟩
  · rintro ⟨c,rfl,rfl⟩
    exact ⟨⟨bip.fst.act c, by simp⟩, bip.snd.act c, by simp⟩

end OAI.NumberTheory.Langlands.Sq

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

lemma _root_.OAI.NumberTheory.Langlands.Mor.SatMono.bip {A B A' B' : R.C} {i : Mor A B} {j : Mor A' B'}
    (h : i.SatMono) (k : j.SatMono) : (bip.map i j).SatMono := by
  have := h.bundle
  have := k.bundle
  exact (ShortExactA.bip ⟨h.monic,i.exact_range,i.range.proj_epic⟩
    ⟨k.monic,j.exact_range,j.range.proj_epic⟩).satMono

namespace SSQ

variable {X Y X' Y' : R.Bundle} (q : SSQ X Y) (r : SSQ X' Y')

def prod : SSQ (X.bip X') (Y.bip Y') :=
  ⟨q.M.bip r.M, bip.map q.i r.i, bip.map q.p r.p,
    q.sat.bip r.sat, (q.short.bip r.short).epic⟩

lemma prod_obj : (q.prod r).obj = q.obj.prod r.obj :=
  (Sq.prod_span rfl rfl).symm

lemma prod_gen : (q.prod r).gen = q.gen.prod r.gen :=
  (Sq.prod_span (Bundle.map_bip_map ..) (Bundle.map_bip_map ..)).symm

def prodDen : IsoA (q.prod r).den.obj (q.den.bip r.den).obj :=
  (q.prod r).denIso (q.short.bip r.short)

end SSQ
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
