module

public import OAI.NumberTheory.Langlands.CounterReceipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Fades
public import OAI.NumberTheory.Langlands.AG.GD.FloorAPI

/-! # Closed supports at a counter -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG Space _root_.CategoryTheory Farm Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type}

open GD

abbrev Pixel (Q : Counter S σ) := Q.gd.Pixel

variable {Q : Counter S σ}

def value (Q : Counter S σ) (s : Q.Pixel) : (Q.ι → ℝ) →ₗ[ℝ] EPicR s.gd :=
  (EPicR.pull s.map).comp Q.H

def Receipt.pixel (r : Q.Receipt) : Q.Pixel :=
  ⟨_,r.ideal.isClosed_vanishing,r.level.2.stable⟩

lemma Receipt.pixel_set (r : Q.Receipt) : r.pixel.set = Q.extent r.d := r.extent.symm

namespace Battalion

variable {B : Battalion S σ} {i j k : B.I}

namespace Move
variable (g : B.Move j k) (f : B.Move i j)

abbrev pixel (s : (B.q i).Pixel) := s.pull f.ref.map

lemma pixel_set (s : (B.q i).Pixel) : (f.pixel s).set = f.region s.set := rfl

variable {s : (B.q i).Pixel} {t : (B.q j).Pixel}

abbrev toSpace (h : t ≤ f.pixel s) := GD.Pixel.send f.ref.map h
abbrev toGD (h : t ≤ f.pixel s) := GD.Pixel.sends f.ref.map h

variable [B.Rich]

lemma comp_pixel (s : (B.q i).Pixel) : (g.comp f).pixel s = g.pixel (f.pixel s) :=
  s.pull_trans _ _

lemma le_comp {u} (h : t ≤ f.pixel s) (p : u ≤ g.pixel t) :
    u ≤ (g.comp f).pixel s := GD.Pixel.le_comp h p

@[simp] lemma id_pixel (s : (B.q i).Pixel) : (id i).pixel s = s := s.pull_refl

variable [Finite σ]

lemma H (v) : (B.q j).H (f.vec v) = EPicR.pull f.ref.map ((B.q i).H v) := by
  change (B.q j).H (f.ref.toMap.vec v) = _
  rw [Map.H_vec _ (B.healthy j), Refine.wd, f.nice.hor]
  change _ - (B.q j).M.cl (f.ref.fee _) = _
  rw [f.nice.cl,H_apply,map_sub]

lemma value (h : t ≤ f.pixel s) (v) :
    (B.q j).value t (f.vec v) = EPicR.pull (f.toGD h) ((B.q i).value s v) := by
  change EPicR.pull t.map ((B.q j).H _) = EPicR.pull _ (EPicR.pull _ _)
  rw [f.H,← EPicR.pull_comp,← EPicR.pull_comp]
  rfl

end Move

variable [B.Rich] [Finite σ]

lemma fades_of_value {s : (B.q i).Pixel} {v} (h : (B.q i).value s v = 0) :
    Fades i s.set ((B.q i).desk.deriv v) := by
  intro j f d k
  rw [show f.poly _ = (B.q j).desk.deriv (f.vec v) from f.hom.poly_deriv _]
  refine .always fun _ g => g.hom.zeroOn (r := [d]) (.line ?_)
  rw [desk_trivial,f.H]
  intro Z I i a r u
  have m : ∀ p, ptMap (i ≫ f.ref.sp) p ∈ s.set := by
    intro p
    rw [ptMap_comp]
    have w := u p
    rw [ptMap_comp] at w
    exact k w
  rw [← EPicR.pull_comp]
  let c := s.liftMap r (a.trans f.ref.map) m
  refine (EPicR.pull_comp c s.map _).trans ?_
  exact (congrArg (EPicR.pull c) h).trans (map_zero _)

variable [FloorAPI R.k]

lemma later_pixel (s : (B.q i).Pixel) :
    Later i (fun j f => ∃ d, f.region s.set = (B.q j).extent d) := by
  obtain ⟨J,a,b,c⟩ := (B.floor i).trim s.closed s.stable
  refine (later_receipt (i:=i) ⟨b,a⟩).mono ?_
  rintro j f ⟨r,h⟩
  refine ⟨r.d,?_⟩
  rw [r.extent,← c]
  exact ((congrArg QIdeal.vanishing h).trans (J.vanishing_pull _)).symm

lemma later_lift (s : (B.q i).Pixel) (I : QIdeal s.space)
    (a : s.gd.KeepsIdeal I) (b : I.FG) :
    Later i (fun j f => ∃ r : (B.q j).Receipt,
      r.pixel ≤ f.pixel s ∧
      ∀ {t} (h : t ≤ f.pixel s), r.ideal.pull t.inc = I.pull (f.toSpace h)) := by
  obtain ⟨J,c,d,e,rfl⟩ := (B.floor i).lift s I a b
  refine (later_receipt (i:=i) ⟨d,c⟩).mono ?_
  rintro j f ⟨r,v⟩
  refine ⟨r,?_,fun _ => by rw [v]; rfl⟩
  change r.ideal.vanishing ⊆ ptMap f.ref.sp ⁻¹' _
  rw [v,J.vanishing_pull]
  exact Set.preimage_mono e

lemma Fades.union {s t : (B.q i).Pixel} {x}
    (p : Fades i s.set x) (q : Fades i t.set x) : Fades i (s ⊔ t).set x := by
  refine later (((later_pixel s).and (later_pixel t)).mono ?_)
  rintro j f ⟨⟨d,h⟩,⟨e,k⟩⟩
  rw [GD.Pixel.set_sup,f.region_union,h,k]
  exact union_extent (by rw [← h]; exact p.move f) (by rw [← k]; exact q.move f)

end Battalion
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
