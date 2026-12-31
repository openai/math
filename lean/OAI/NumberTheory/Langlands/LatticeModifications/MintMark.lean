module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Box

/-! # Marking dependence of mosaic centers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Mosaic

variable {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)
  {A : Type} [CommRing A]

def blockBases (k : Gauge n E A) : a.Bases A := fun b => k b.val.factor

lemma left_face (l : a.Levels) (k : Gauge n E A) (g : a.Bases A) (z : Aˣ)
    (v : Fin (w.length+1)) :
    k * a.face l g z v = a.face l (a.blockBases k * g) z v * k := by
  funext e
  simp only [Pi.mul_apply]
  induction e, v using a.vertex_cases with
  | boundary e v h =>
    rw [a.face_boundary _ _ _ _ _ h, a.face_boundary _ _ _ _ _ h,dial_comm]
  | block b hb v =>
    rw [a.face_vertex _ _ _ ⟨b,hb⟩ _ (a.exponents_ruler l),
      a.face_vertex _ _ _ ⟨b,hb⟩ _ (a.exponents_ruler l)]
    simp [blockBases,mul_assoc]

end Mosaic

namespace Wall.Shape.Center

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
  {j : R.JAll}

lemma smul_targets (hj : j ∈ R.JBox) {x} (hx : x ∈ c.targets C t h) :
    j • x ∈ c.targets C t h := by
  obtain ⟨l,g,e⟩ := hx
  obtain ⟨k,hk⟩ := F.lift_unit (R.mem_JBox.mp hj c.i)
  refine ⟨l,c.a.blockBases k * g,?_⟩
  funext v
  rw [Scene.smul_lat, e, ← hk, mint_lat, mint_lat]
  change Coset.mk _ (_ * _) = _
  rw [Mosaic.left_face,map_mul,Coset.mk_mul_map]
  rfl

lemma smul_tube (hj : j ∈ R.JBox) {d x} (hx : x ∈ c.tube C t h d) :
    j • x ∈ c.tube C t h d :=
  let ⟨_,hy,near⟩ := hx; ⟨_,c.smul_targets C t h hj hy, near.smul j⟩

lemma depth_smul (hj : j ∈ R.JBox) (D) (x) :
    c.depth C t h D (j • x) = c.depth C t h D x := by
  unfold depth
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => or_congr_right ⟨fun hx => ?_, c.smul_tube C t h hj⟩
  simpa using c.smul_tube C t h (R.JBox.inv_mem hj) hx

lemma close_of_tube {x d} (hx : x ∈ c.tube C t h d) :
    Coset.Close (F.depth d) (Coset.mk F.W 1) ((x c.i).lat (Fin.last _)) := by
  obtain ⟨_,⟨l,g,e⟩,near⟩ := hx
  rw [← mint_last c C t h l g, ← e]
  exact (near.symm c.i).lat _

lemma jbox_of_depth {x : C.Strings} {D}
    (hx : 0 < c.depth C t h D x)
    (hj : 0 < c.depth C t h D (j • x)) :
    j ∈ R.JBox := by
  obtain ⟨d,hd,hh⟩ := exists_between (lt_min hx hj)
  rw [lt_min_iff] at hh
  apply R.mem_JBox.mpr
  intro i
  rw [c.eq i]
  apply F.mem_unit_of_close hd
  refine (c.close_of_tube C t h <|
    c.mem_tube_of_lt_depth C t h hd.le hh.2).trans ?_
  rw [Scene.smul_lat, ← mul_one (F.gauge (j c.i))]
  nth_rw 1 [mul_one]
  exact (c.close_of_tube C t h <| c.mem_tube_of_lt_depth C t h hd.le hh.1).symm.smul (.refl ..)

open Classical

/-- Address witness. -/
def root (x : C.Strings) : R.JAll :=
  if hx : ∃ j : R.JAll, 0 < c.depth C t h 1 (j⁻¹ • x) then hx.choose else 1


lemma root_spec {x : C.Strings} {D}
    (hx : 0 < c.depth C t h D (j⁻¹ • x)) :
    j⁻¹ * c.root C t h x ∈ R.JBox := by
  replace hx : 0 < c.depth C t h 1 (j⁻¹ • x) := by
    rcases le_total D 1 with le|le
    · exact hx.trans_le (c.depth_mono C t h le)
    · rw [depth_min _ _ _ _ le]; exact lt_min zero_lt_one hx
  have hy := (show 0 < c.depth C t h 1 ((c.root C t h x)⁻¹ • x) by
    have ex : ∃ j : R.JAll, 0 < c.depth C t h 1 (j⁻¹ • x) := ⟨_, hx⟩
    rw [root, dite_eq_left ex]
    exact ex.choose_spec)
  apply c.jbox_of_depth C t h hy
  simpa [mul_smul]

variable {L : Type*} [MulAction R.JAllᵐᵒᵖ L] (A : Set L)

open MulOpposite

lemma toll_root (fixed : ∀ l, l ∈ A → ∀ j ∈ R.JBox, op j • l ∈ A)
    {D} (hd : 0 ≤ D) (x : C.Strings) (l : L) :
    c.toll C t h A D x l =
      A.indicator (fun _ => c.depth C t h D ((c.root C t h x)⁻¹ • x))
        (op (c.root C t h x) • l) := by
  apply le_antisymm
  · have hn := Set.indicator_nonneg
      (fun _ _ => c.depth_nonneg C t h (x := (c.root C t h x)⁻¹ • x) hd) (s := A)
      (a := op (c.root C t h x) • l)
    rw [toll_le_iff]
    refine ⟨hn, ?_⟩
    intro j hj
    rcases le_or_gt (c.depth C t h D (j⁻¹ • x)) 0 with le | pos
    · exact le.trans hn
    have hbox := c.root_spec C t h pos
    rw [Set.indicator_of_mem (by simpa [← mul_smul] using fixed _ hj _ hbox),
      ← depth_smul _ _ _ _ hbox D ((c.root C t h x)⁻¹ • x)]
    simp [mul_smul]
  · by_cases hm : op (c.root C t h x) • l ∈ A
    · rw [Set.indicator_of_mem hm]
      exact ((c.toll_le_iff C t h A).mp le_rfl).2 _ hm
    · rw [Set.indicator_of_notMem hm]
      exact c.toll_nonneg ..

end Wall.Shape.Center
end OAI.NumberTheory.Langlands.LatticeModifications
