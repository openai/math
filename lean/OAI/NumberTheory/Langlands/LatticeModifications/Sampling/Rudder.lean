module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.River

/-! # Perturbing axis coordinates -/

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

variable [NeZero O.level] {j} {lt : j ≤ d}

lemma norm_same {A : Type*} [SeminormedAddCommGroup A] [IsUltrametricDist A] {x y : A}
    (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← dist_eq_norm,← dist_zero_right] at h
  rw [← dist_zero_right,IsUltrametricDist.dist_eq_max_of_dist_ne_dist ..,max_eq_right h.le,
      dist_zero_right]
  exact h.ne

namespace Axis
variable (a : Axis H lt) (h : River H W ct ℓ u)
    {x : Rider W ct ℓ a.toFace} (hx : u x.site < m)
include h hx

open Filter Topology

lemma stroke (w : Dial O d j → F.K) (time : w none = 0) (small : ∀ i, ‖w i‖ < 1) :
    ∃ (y : Rider W ct ℓ a.toFace) (b : F.K), u y.site < m ∧ dist b 1 < 1 ∧
      y.root = x.root ∧ y.red = x.red ∧ x.Knits y ∧
      ∀ i, y.val (a.coords i) = x.val (a.coords i) + w i * b := by
  have evt : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∀ i, ‖w i‖ * r < 1 :=
    eventually_all.mpr fun i => (continuous_const.mul continuous_id').continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using small i))
  obtain ⟨s,hs,len⟩ := (evt.and self_mem_nhdsWithin).exists
  obtain ⟨δ,dc,dr,dr'⟩ := BLine.Disk.exists_between (0 : F.K) zero_le_one len
  have zero : BLine.pt (0 : F.K) ∈ δ.box.set := by
    rw [δ.box_set]
    change dist 0 δ.c ≤ _
    simpa [dc] using zero_le_one.trans dr.le

  obtain ⟨J⟩ := Rig.obtain zero
  obtain ⟨I,f,r,e⟩ := a.rail x h.world (J := J.toFount)
    (fun i => algebraMap _ _ (x.val (a.coords i)) + algebraMap _ _ (w i) * J.t)
    (fun i => ⟨by simp [J.eq],_,hs i,fun z => by
      simp only [map_add,map_mul,AlgHom.commutes,Algebra.algebraMap_self,
        RingHom.id_apply,add_sub_cancel_left,norm_mul]
      have q := J.hit z
      rw [δ.box_set] at q
      change dist _ δ.c ≤ δ.r at q
      rw [dc,dist_zero_right] at q
      exact mul_le_mul_of_nonneg_left (q.trans dr'.le) (norm_nonneg _)⟩)
    (by rw [time,map_zero,zero_mul,add_zero]; rfl)
  let D : BLine.Disk F.K := ⟨0,1,zero_lt_one,1,norm_one⟩
  obtain ⟨z,l,v⟩ := h.row J f r (δ := D) (by
      rw [δ.box_set]
      intro z hz
      refine interior_maximal δ.opened_subset_closed δ.isOpen_opened ?_
      change z δ.c < _
      rw [dc]; exact lt_of_le_of_lt hz dr)
    (by simp [D]) (a := 1) (by simp [D]) hx
  obtain ⟨⟨k,g⟩,c⟩ := e z
  refine ⟨_,_,v,l,r.root _,g,k,fun i => ?_⟩
  rw [c,map_add,map_mul,AlgHom.commutes,AlgHom.commutes]; rfl

lemma poke (i : Tail O d j) {c : F.K} (hc : ‖c‖ < 1) :
    ∃ y : Rider W ct ℓ a.toFace, u y.site < m ∧
      y.root = x.root ∧ y.red = x.red ∧ x.Knits y ∧
      (∀ e, e ≠ some (.inr i) → y.val (a.coords e) = x.val (a.coords e)) ∧
      ‖y.val (a.extra i) - x.val (a.extra i)‖ = ‖c‖ := by
  obtain ⟨y,b,v,l,r,d,k,g⟩ := a.stroke h hx
    (fun e => if e = some (.inr i) then c else 0) (by simp)
    (fun _ => by split; exact hc; simp)
  have b1 : ‖b‖ = 1 := by
    rw [← norm_one (α := F.K)]
    exact norm_same (by simpa [← dist_eq_norm])
  refine ⟨y,v,r,d,k,fun e he => by rw [g,ite_eq_right he,zero_mul,add_zero],?_⟩
  change ‖y.val (a.coords (some (.inr i))) - x.val (a.coords (some (.inr i)))‖ = _
  rw [g,ite_eq_left rfl,add_sub_cancel_left,norm_mul,b1,mul_one]

end Axis
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
