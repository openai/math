module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Tape
import OAI.NumberTheory.Langlands.BLine.DiskSup

/-! # Flowing along flat rides -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}

open AlgebraicGeometry.Langlands.Berk MulOpposite

/-- Score v has negative-PSH ride tests. -/
structure River (H : Hasse s d) (W : World C σ X) (ct : Y.Activation r C)
    (ℓ : D.Stone) (v : X → ℝ) : Prop where
  world : W.Valid
  bdd : BddBelow (Set.range v)
  flow {p : Face H} {x : Rider W ct ℓ p} {I} (r : x.Ride I) :
    WPSHOn (inner F.K I.A) fun z => -v (r.seat z).site

namespace World.Tape
variable {crest : Y.Crest ct} {b : Budget Y.special}
    (h : W.Tape crest s Z b ℓ m u) (v : W.Valid) (H : Hasse s d)
include h v

lemma feed_rot (i : R.JAll) : River H W ct (op i • ℓ) (fun x => u (i • x)) where
  world := v
  bdd := h.loc.below.mono (by rintro _ ⟨_,rfl⟩; exact Set.mem_range_self _)
  flow r := h.flat i r.test

lemma feed : River H W ct ℓ u := by simpa using h.feed_rot v H 1

end World.Tape


namespace River

variable (h : River H W ct ℓ u)
         {p : Face H} {x : Rider W ct ℓ p}
         {b : BLine.Box F.K} {k : F.K}
         (J : Rig F b k) {I} (f : J.Cover I)
include h

lemma draw (r : x.Ride I) :
    ∃ v, BLine.WPSHOn (interior b.set) v ∧ -u x.site ≤ v k ∧
      ∀ y, BLine.pt y ∈ b.set → ∀ a, -a < v y →
        ∃ z : I.Spot, z (f.map J.t) = y ∧ u (r.seat z).site < a := by
  obtain ⟨c,hc⟩ := h.bdd
  obtain ⟨v,w,s,t⟩ := J.push_box f _
      ⟨-c,by rintro _ ⟨_,rfl⟩; exact neg_le_neg (hc (Set.mem_range_self _))⟩ (h.flow r)
  refine ⟨v,w,by simpa [r.center] using s,fun y hy a lt => ?_⟩
  obtain ⟨z,e,l⟩ := t _ hy _ lt
  exact ⟨z,e,neg_lt_neg_iff.mp l⟩

lemma row (r : x.Ride I) {δ : BLine.Disk F.K} (sub : δ.closed ⊆ interior b.set)
    (cen : dist k δ.c ≤ δ.r) {a} (ha : dist a δ.c = δ.r)
    {m} (hm : u x.site < m) :
    ∃ z : I.Spot, dist (z (f.map J.t)) a < δ.r ∧ u (r.seat z).site < m := by
  obtain ⟨v,w,s,t⟩ := h.draw J f r
  have wd := w.mono sub

  have lt := ((neg_lt_neg hm).trans_le s).trans_le (wd.isLUB_closed.1 ⟨k,cen,rfl⟩)
  have lub := (wd.mono (fun _ h => h.le)).isLUB_residue ha
  obtain ⟨_,⟨y,hy,rfl⟩,l,_⟩ := lub.exists_between lt
  obtain ⟨z,e,l⟩ := t y (interior_subset (sub ((IsUltrametricDist.dist_triangle_max y a δ.c).trans
    (max_le (Metric.mem_ball.mp hy).le ha.le)))) _ l
  exact ⟨z,by rw [e]; exact hy,l⟩

end River
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
