module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Wire
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Whittle

/-! # Adjustable lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse
open AG Space GD _root_.CategoryTheory Order

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {s : Pixel G} {d : ℕ}
         {H : Hasse s d} {ι : X ⟶ Y} {A : CommAlgCat.{0} k} {y : Y A}
         {n : ℤ} (P : H.Proper n)

lemma Jig.linear {J : H.Jig ι y} {i u v} (hu : J.Right i u) (hv : J.Right i v) (a : A) :
    J.Right i (u + a * (v - u)) := by
  intro B x f e
  rw [map_add,map_mul,map_sub,hv x f e,hu x f e,sub_self,mul_zero,add_zero]

include P

lemma Wire.target (w : H.Wire ι y) (i : Fin d)
    (cl : ClosedImm ((H.step i.val).inc ≫ ι))
    (q : PrimeSpectrum A) (h : ∀ a, w.toJig.Right i a → a ∈ q.asIdeal) :
    ∃ z ∈ (H.step (i.val+1)).set, ptMap ι z = point y q := by
  obtain ⟨B,x,p,e,surj,t⟩ := closed_table cl y
  have van (a) (r : w.toJig.Right i a) : toResidue q a = 0 :=
    show a ∈ (primeMap (toResidue q) ⊥).asIdeal by rw [primeMap_toResidue]; exact h _ r
  have ker (a : A) (ha : p a = 0) : toResidue q a = 0 := by
    have := van (w.val i + a) (by
      intro C z f c
      rw [map_add,w.read i z f c]
      obtain ⟨g,-,rfl⟩ := t z f c
      rw [ConcreteCategory.comp_apply,ha,map_zero,add_zero])
    rwa [map_add,van _ (w.read i),zero_add] at this
  let g := CommAlgCat.ofHom (p.hom.liftOfSurjective surj (toResidue q).hom (fun a => ker a))
  have eq : p ≫ g = toResidue q := by
    ext a
    exact p.hom.liftOfSurjective_apply surj (toResidue q).hom (fun a => ker a) _
  let x' := (H.step i.val).space.map g x
  have v : Y.map (toResidue q) y = ι.app x'.val := by
    rw [←eq,Y.map_comp,e]
    exact ((H.step i.val).inc ≫ ι).naturality g x |>.symm
  refine ⟨point x'.val ⊥, (w.vanish P v ((mem_red_iff _).mp x'.property ⊥)).mpr
    (van _ (w.read i)),?_⟩
  rw [ptMap_point,←v,point_toResidue]

def Wire.head (w : H.Wire ι y) {j} (h : j ≤ d) (i : Fin j) : A :=
  w.val (i.castLE h)

lemma Wire.adjust [TopologicalSpace.NoetherianSpace (PrimeSpectrum A)]
    (w : H.Wire ι y)
    (cl : ∀ i : Fin d, ClosedImm ((H.step i.val).inc ≫ ι))
    {p : PrimeSpectrum A} {s : Set (PrimeSpectrum A)} (hs : IsClosed s)
    {D} (h : d ≤ D) (cap : CapAt p s D)
    (cost : ∀ q ∈ s, q ≤ p → ∀ i : Fin d,
      ∀ z ∈ (H.step (i.val+1)).set, ptMap ι z = point y q →
        coheight q ≤ (D - (i.val+1) : ℕ)) {j} (hd : j ≤ d) :
    ∃ w : H.Wire ι y, CapAt p (cutBy s (w.head hd)) (D-j) := by
  induction j with
  | zero => exact ⟨w,fun q h => cap q h.1⟩
  | succ j ih =>
    have le : j ≤ d := by omega
    let i : Fin d := ⟨j,hd⟩
    obtain ⟨w,k⟩ := ih le
    rw [show D-j = (D-(j+1))+1 by omega] at k
    obtain ⟨v,hv,k⟩ := k.adjust (isClosed_cutBy hs _)
      (fun _ _ => Jig.linear) ⟨w.val i,@w.read i⟩ (by
        intro q qs qp b
        obtain ⟨z,hz,e⟩ := w.target P i (cl i) q b
        exact cost q qs.1 qp i z hz e)
    let a := Function.update w.val i v
    have r (t) : w.toJig.Right t (a t) := by
      by_cases h : t = i
      · subst t
        rw [show a i = v by simp [a]]
        exact hv
      rw [show a t = w.val t by simp [a,h]]
      exact w.read _
    refine ⟨⟨_,a,r⟩,fun q ⟨qs,m⟩ => k q ⟨⟨qs,fun t => ?_⟩,?_⟩⟩
    · have n : t.castLE le ≠ i := fun e => (ne_of_lt t.isLt) (congrArg Fin.val e)
      have e : a (t.castLE le) = w.val _ := Function.update_of_ne n ..
      rw [Wire.head,← e]
      exact m t.castSucc
    · simpa [a] using (show a i ∈ q.asIdeal from m (Fin.last j))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse
