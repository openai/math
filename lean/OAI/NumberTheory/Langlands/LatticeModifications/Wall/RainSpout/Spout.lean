module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Segment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutter

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


namespace RainSpout

open Shape Profile

section

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  (f g : A →+* B) (q : A →+* C) (t : A)
  (hf : f t = 0) (hg : g t = 1)
  (hu : ∀ a, IsUnit (f a) → IsUnit (g a) → IsUnit a)
  {n : ℕ} {E : Type}
include hf hg hu

private lemma line {x y : Gauge n E A} (e : Gauge.map q x = Gauge.map q y) :
    ∃ z, Gauge.map f z = Gauge.map f x ∧ Gauge.map g z = Gauge.map g y ∧
      Gauge.map q z = Gauge.map q x := by
  let m i := Matrix.of fun a b =>
    (x i).val a b + t * ((y i).val a b - (x i).val a b)
  have ef i : f.mapMatrix (m i) = (Gauge.map f x i).val :=
    Matrix.ext fun a b => by
      change f (_ + _) = f ((x i).val a b)
      rw [map_add, map_mul, hf, zero_mul, add_zero]
  have eg i : g.mapMatrix (m i) = (Gauge.map g y i).val :=
    Matrix.ext fun a b => by
      change g (_ + _) = g ((y i).val a b)
      rw [map_add, map_mul, hg, one_mul, map_sub, add_sub_cancel]
  have eq i : q.mapMatrix (m i) = (Gauge.map q x i).val :=
    Matrix.ext fun a b => by
      have E : q ((y i).val a b) = q ((x i).val a b) :=
        congrArg (fun v => (v i).val a b) e.symm
      change q (_ + _) = q ((x i).val a b)
      rw [map_add, map_mul, map_sub, E, sub_self, mul_zero, add_zero]
  have unit i : IsUnit (m i) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply hu
    · rw [f.map_det, ef, ← Matrix.isUnit_iff_isUnit_det]; exact Units.isUnit _
    · rw [g.map_det, eg, ← Matrix.isUnit_iff_isUnit_det]; exact Units.isUnit _
  exact ⟨fun i => (unit i).unit, funext fun i => Units.ext (ef i),
    funext fun i => Units.ext (eg i), funext fun i => Units.ext (eq i)⟩

private lemma vertex {p : Profile n E} {x y : p.VertexData A}
    (e : VertexData.map q x = VertexData.map q y) :
    ∃ z, VertexData.map f z = VertexData.map f x ∧
      VertexData.map g z = VertexData.map g y ∧ VertexData.map q z = VertexData.map q x := by
  choose u uf ug uq using fun i => line f g q t hf hg hu (x := x.1 i) (y := y.1 i)
    (congrArg (fun v => v.1 i) e)
  obtain ⟨v, vf, vg, vq⟩ := line f g q t hf hg hu (x := x.2) (y := y.2) (congrArg Prod.snd e)
  exact ⟨(u, v), Prod.ext (funext uf) vf, Prod.ext (funext ug) vg, Prod.ext (funext uq) vq⟩

private lemma matrices {x y : S.Matrices A}
    (e : Matrices.map q x = Matrices.map q y) :
    ∃ z, Matrices.map f z = Matrices.map f x ∧ Matrices.map g z = Matrices.map g y ∧
      Matrices.map q z = Matrices.map q x := by
  choose z ef eg eq using fun i => vertex f g q t hf hg hu
    (x := x i) (y := y i) (congrFun e i)
  exact ⟨z, funext ef, funext eg, funext eq⟩

end

open JetRing
variable {A B : R.Alg}

private lemma sq (f : A ⟶ B) (t) :
    (core.proj R.p B).hom ((core.map R.p f).hom.toRingHom t) = f ((core.proj R.p A).hom t) :=
  ConcreteCategory.congr_hom (core.map_proj R.p f) t

private lemma proj [PerfectRing A R.p] : Function.Bijective (core.proj R.p A).hom :=
  ConcreteCategory.bijective_of_isIso _

private lemma factor [PerfectRing A R.p] [PerfectRing B R.p]
    (t : A) (f g : A ⟶ B) (hf : f t = 0) (hg : g t = 1) :
    ∃ u, R.jetMap ⊤ f u = 0 ∧ R.jetMap ⊤ g u = 1 := by
  obtain ⟨u, rfl⟩ := proj.2 t
  have ef : (core.map R.p f).hom.toRingHom u = 0 :=
    proj.1 (by rw [sq, map_zero]; exact hf)
  have eg : (core.map R.p g).hom.toRingHom u = 1 :=
    proj.1 (by rw [sq, map_one]; exact hg)
  refine ⟨JetRing.of (WittVector.teichmuller R.p u), ?_, ?_⟩
  · rw [Ground.jetMap, JetRing.map_of, WittVector.map_teichmuller, ef]
    simp
  · rw [Ground.jetMap, JetRing.map_of, WittVector.map_teichmuller, eg]
    simp

def UnitLaw (R : Roster) : Prop :=
  ∀ (A : R.Alg) (x : R.Jet ⊤ A), IsUnit (residue (by simp) x) → IsUnit x

private lemma unit_map (f : A ⟶ B) {x : R.Jet ⊤ A} (h : IsUnit (R.jetMap ⊤ f x)) :
    IsUnit (f ((core.proj R.p A).hom (residue (by simp) x))) := by
  have k := (h.map (residue (by simp))).map (core.proj R.p B).hom
  rwa [residue_eq, Ground.jetMap, coeff_map, sq, ← residue_eq] at k

private lemma unit_both (h : UnitLaw R) [PerfectRing A R.p] (f g : A ⟶ B)
    (hu : ∀ a, IsUnit (f a) → IsUnit (g a) → IsUnit a)
    (x : R.Jet ⊤ A) (hf : IsUnit (R.jetMap ⊤ f x)) (hg : IsUnit (R.jetMap ⊤ g x)) :
    IsUnit x := by
  apply h
  have k := hu _ (unit_map f hf) (unit_map g hg)
  let e := RingEquiv.ofBijective _ (proj (A := A))
  change IsUnit (e _) at k
  simpa using k.map e.symm

lemma bridge (h : UnitLaw R) (P : Prism R.k) {l : ℕ}
      {x y : S.atlas ⊤ P.R}
      (e : (rainfloor x : S.atlas l _) = rainfloor y) :
    ∃ (A : R.Alg) (_ : PerfectRing A R.p) (_ : IsDomain A)
      (k : P.R ⟶ A) (f g : A ⟶ P.R) (z : S.atlas ⊤ A),
      k ≫ f = 𝟙 _ ∧ k ≫ g = 𝟙 _ ∧
      (S.atlas ⊤).map f z = x ∧ (S.atlas ⊤).map g z = y ∧
      rainfloor z = (S.atlas l).map k (rainfloor x) := by
  obtain ⟨A, _, _, k, f, g, t, ht⟩ := rainSegment P
  obtain ⟨u, ef, eg⟩ := factor t f g ht.z ht.o
  have scale (x : S.atlas ⊤ P.R) :
      rainfloor ((S.atlas ⊤).map k x) = (S.atlas l).map k (rainfloor x) :=
    (S.forget le_top).naturality _ _
  obtain ⟨z, zf, zg, ze⟩ := matrices _ _ (lower (show (l : ℕ∞) ≤ ⊤ from le_top)) _ ef eg
    (unit_both h f g ht.unit)
    (x := (S.atlas ⊤).map k x) (y := (S.atlas ⊤).map k y) (S := S)
    ((scale x).trans ((congrArg ((S.atlas l).map k) e).trans (scale y).symm))
  refine ⟨A, ‹_›, ‹_›, k, f, g, z, ht.idf, ht.idg, ?_, ?_, ze.trans (scale x)⟩
  · exact zf.trans (((S.atlas ⊤).map_comp k f x).symm.trans
      (by rw [ht.idf, Space.map_id]))
  · exact zg.trans (((S.atlas ⊤).map_comp k g y).symm.trans
      (by rw [ht.idg, Space.map_id]))

end RainSpout
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
