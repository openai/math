module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Shift

/-!
# Frobenius and thickening

Verschiebung after Frobenius after truncation is p-multiplication.
Hence we get an inclusion for Frobenius as a consequence of
strictness for truncation and Verschiebung. To see losslessness,
use that although the Frobenius image might be smaller, it has the
same residue width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
  {A D : Node p} {k l : ℕ} {R : ℝ} {f g : Image}

lemma pull_comp {X Y Z : AL} (P : Em B.geo Z) (a : Y →+ Z) (b : X →+ Y) :
    pull P X (a.comp b) = pull (pull P Y a) X b := by
  apply eq_by
  intro _ _
  rw [read_pull, read_pull, read_pull]
  exact and_congr_right fun h => (and_iff_right (h.anchor_post Y b)).symm

lemma pull_onto {X Y : AL} {P : Em B.geo Y} (h : floorQ ≤ P)
    (v : X →+ Y) (onto : Function.Surjective v) :
    rk (pull P X v) = rk P := by
  have e : floorQ = listen P floorQ v := by
    refine le_antisymm (floor_listen h le_rfl v) (le_by ?_)
    intro m x hx
    choose g hg using onto
    refine Model.read_listen.mpr ⟨_,?_,hx.anchor_post X g⟩
    simp_rw [hg,sub_self]
    exact m.read_const _ _
  simpa only [← e,rk_floor,zero_add,add_zero,pull] using rk_listen_add P floorQ v

abbrev node {n} (A : Sample p n) := Node.mk n A

set_option backward.isDefEq.respectTransparency.types false in
lemma image_power (A : Sample p k) [CharP A p] (j : ℕ) :
    ∃ D : Sample p k, ∃ h : D ≤ A, D.width = A.width ∧
      ∃ v : A →+* D, Function.Surjective v ∧
        iterateFrobenius A p j = (Sample.incl h).comp v := by
  let r := A.embed.comp (iterateFrobenius A p j)
  let D := Sample.ofMap r
  let v := D.codRestrict r (fun x => ⟨x,rfl⟩)
  have h : D ≤ A := by rintro _ ⟨_,rfl⟩; exact A.mem _
  refine ⟨D,h,?_,v,?_,RingHom.ext fun _ => A.injective rfl⟩
  · suffices D.residue = A.residue by rw [Sample.width,Sample.width,this]
    refine le_antisymm (Sample.down_mono _ h) ?_
    intro b hb
    obtain ⟨a,rfl⟩ := (A.residue.mem_iff _).mp hb
    have surj : Function.Surjective (iterateFrobenius A.residue p j) :=
      Finite.surjective_of_injective (RingHom.injective _)
    obtain ⟨y,rfl⟩ := surj a
    obtain ⟨x,rfl⟩ := A.reduce_surj _ y
    refine (D.mem_down _ _).mpr ⟨v x,?_⟩
    rw [Sample.embed_codRestrict,RingHom.comp_apply,← A.embed_reduce,
      iterateFrobenius_def,iterateFrobenius_def,map_pow]
  · intro d
    obtain ⟨x,e⟩ := D.mem d
    exact ⟨x,D.injective e⟩

abbrev fr (A : Node p) [CharP A.s p] (l j) :=
  (Stack.map p l (iterateFrobenius A.s p j)).toAddMonoidHom

lemma raised_cap (hf : Cap A k f) (j) : Cap A (k+j) (slide (fee p j) f) := by
  simpa [fee] using move_cap hf (k+j)

namespace Hub

variable (H) [EmMetricTheorem]

lemma included {n} {A D : Sample p n} (h : A ≤ D) (hf : Cap (node A) l f) :
    Pulls (H.display (node A) l f) (H.display (node D) l f)
      (Stack.map p l (Sample.incl h)).toAddMonoidHom :=
  H.incl (A := node A) (D := node D) ⟨le_rfl,show A ≤ D.down le_rfl by simpa⟩ le_rfl (Sample.incl h)
    (fun _ => (Ball.reduce_self ..).symm) hf

variable [CharP A.s p]

lemma frob_rank (hf : Cap A k f) (j) :
    rk (pull (H.display A k f) (pile p k A.s) (fr A k j)) =
      k * ∫ x, f x ∂rays := by
  obtain ⟨D,h,w,v,t,e⟩ := image_power A.s j
  have fd : Cap (node D) k f := hf.mono w.ge le_rfl
  have r : fr A k j = (Stack.map p k (Sample.incl h)).toAddMonoidHom.comp
      (Stack.map p k v).toAddMonoidHom := by
    rw [fr,e]; exact AddMonoidHom.ext fun _ => Stack.map_comp ..
  rw [r, pull_comp (Y := pile p k D),← pulls_iff.mp (H.included h fd),
    pull_onto (H.profile fd).floor _ (Stack.map_surjective _ _ t)]
  exact (H.works _ _).rank fd

lemma thick (h : k ≤ l) (hf : Cap A l f) :
    Pulls (H.display A k f) (H.display A l f) (Stack.thicken h) := by
  refine pulls_iff.mpr (em_eq_of_rk (Sends.pull ?_ (H.profile (trunc_cap hf h)).floor) ?_).symm
  · intro m x hx
    obtain ⟨_,y,rfl⟩ := H.lift hf h hx
    simp_rw [Stack.thicken_trunc,mul_comm _ (_ ^ _)]
    exact H.mul_const hf _ m y
  rw [Stack.thicken,pull_comp (Y := pile p k A.s),← pulls_iff.mp (H.shift h hf),
    (H.works _ _).rank (trunc_cap hf h),H.frob_rank (shift_cap hf h),spread,integral_slide]

lemma frobenius (hf : Cap A k f) (j) :
    Pulls (H.display A k (slide (fee p j) f)) (H.display A k f) (fr A k j) := by
  have e := pulls_iff.mp (H.thick (Nat.le_add_right ..) (raised_cap hf j))
  rw [Stack.thicken,pull_comp (Y := pile p k A.s),
    ← pulls_iff.mp (H.shift _ (raised_cap hf j)),Nat.add_sub_cancel_left,spread,
    slide_slide,neg_add_cancel,slide_zero] at e
  exact pulls_iff.mpr e

lemma plain_frob (hf : OFit .base A.s f) (j) :
    Pulls (H.q A (slide (fee p j) f)) (H.q A f)
      (iterateFrobenius A.s p j).toAddMonoidHom := by
  have cg : Cap A 1 (slide (fee p j) f) := one_cap.mpr (hf.frob j)
  refine pulls_iff.mpr (eq_by fun m x => ?_)
  have eq (g) (hg : Cap A 1 g) y :
      m.Read (H.q A g) y ↔ m.Read (H.display A 1 g) (fun i => Stack.teich p 1 (y i)) := by
    rw [H.read_top hg]
    simp only [top,Stack.head_teich]
  rw [eq _ cg,pulls_iff.mp (H.frobenius (one_cap.mpr hf) j),read_pull,read_pull,
    eq _ (one_cap.mpr hf)]
  change (_ ∧ m.Read (H.display A 1 f) (fun i => Stack.map p 1 _ (Stack.teich p 1 (x i)))) ↔ _
  simp only [Stack.map_teich]
  refine and_congr ⟨fun h => ?_,fun h => h.anchor_post _ _⟩ Iff.rfl
  simpa only [floorQ,top,Stack.head_teich] using h.anchor_post (labOf A.s) top

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
