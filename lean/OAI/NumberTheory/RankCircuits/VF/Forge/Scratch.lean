/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Spin
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Scratch

/-- Kernel of the leakage test. -/
def ker (U : V.Sub) (f : V ⟶ₕ V) := U ⊓ f.preimage U

@[legal] theorem legal_ker : Legal (ker (V:=V)) := by unfold ker; legal

theorem ker_le (U : V.Sub) (f) : ker U f ≤ U := inf_le_left

theorem image_ker (U : V.Sub) (f : V ⟶ₕ V) : f.image (ker U f) ≤ U :=
  Hom.image_le.mpr inf_le_right

theorem leak_eq {D U : V.Sub} (d : D ≤ U) (f : V ⟶ₕ V) :
    ((f.image D) ⊔ U).dim = U.dim + D.dim - (ker U f ⊓ D).dim := by
  have h := (f.image D).leak_eq U
  rw [Hom.leak_image,Sub.leak] at h
  rw [inf_comm,ker,← inf_assoc,inf_eq_left.mpr d]
  linarith only [h]

theorem against {D U : V.Sub} {f m : V ⟶ₕ V}
    (d : D ≤ U) (h : f.image D ⊆ₐ[g] m.image D ⊔ U) :
    ((f.image U).leak U).val ≤ₐ[g.v]
      ((m.image U).leak U + (ker U m).leak D).val := by
  have i : f.image D ⊔ U ⊆ₐ[g] m.image D ⊔ U := by
    intro x hx
    obtain ⟨_,a,_,b,rfl⟩ := Sub.mem_sup.mp hx
    exact Sub.add_mem _ (h a) ((le_sup_right : U ≤ m.image D ⊔ U) b)
  have t := i.approx_dim
  rw [leak_eq d,leak_eq d] at t
  rw [Hom.leak_image,Hom.leak_image]
  change (U.dim - (ker U f).dim).val ≤ₐ[_]
    (U.dim - (ker U m).dim + ((ker U m).dim - (ker U m ⊓ D).dim)).val
  xrtrop -triggers only [t, Sub.dim_mono (inf_le_left (a:=ker U f) (b:=D))]

private theorem step {f : ℕˢ → G.R} (l : Legal f) {N : ℕˢ} [G.Small (HFin N)]
    {d} (h : f N - f 0 < G.res N * d) :
    ∃ i : HFin N, f (hval i + 1) - f (hval i) ≤ d := by
  classical
  by_contra k
  apply h.not_ge
  have e := Scale.sum_const (I:=HFin N) d
  rw [hcard_hFin] at e
  exact le_trans e.ge ((Scale.sum_mono (I:=HFin N) (f:=fun _ => d)
    (g:=fun i => f (hval i + 1) - f (hval i)) (by legal) (by legal)
    (fun i => le_of_not_gt (fun h => k ⟨i,h.le⟩))).trans_eq (l.sum_step N))

/-- Pick a test at least as leaky up to dimension/number of tests.
Hypothesis: on the kernel of an earlier test, target leakage passes
through our test via the same kernel. -/
theorem scratch {N : ℕˢ} [G.Small (HFin N)] [(g.eye G).q.Small (HFin N)]
    (U : V.Sub) (f : V ⟶ₕ V) (t : ℕˢ → (V ⟶ₕ V))
    {d} (many : U.dim < G.res N * d)
    (line : ∀ i < N, ∀ j < i,
      f.image (ker U (t j)) ⊆ₐ[g] (t i).image (ker U (t j)) ⊔ U)
    (l : Legal t := by legal) :
    ∃ i < N, ((f.image U).leak U).val ≤ₐ[g.v] (((t i).image U).leak U + d).val := by
  let K (j : HFin N) := ker U (t (hval j))
  let piece i (j : HFin N) := if hval j < i then K j else ⊥
  let D i := ⋁ₕ j, piece i j
  have kp {i} {j : HFin N} (h : hval j < i) : K j ≤ D i := by
    rw [← ite_eq_left h (t:=K j) (e:=⊥)]
    exact Sub.le_join (piece i) j
  have low i : D i ≤ U :=
    Sub.join_le (fun j => by unfold piece; split; exact ker_le ..; exact bot_le)
  have r : (D N).dim - (D 0).dim < G.res N * d :=
    lt_of_le_of_lt ((sub_le_self _ (D 0).dim_nonneg).trans (Sub.dim_mono (low N))) many
  obtain ⟨v,y⟩ := step (f:=fun i => (D i).dim) (by legal) r
  let i := hval v
  have hi : i < N := by unfold i; standardize; exact v.isLt
  have inc : D i ≤ D (i+1) :=
    Sub.join_le (fun j => by
      unfold piece
      split
      · exact kp (lt_trans ‹_› (by standardize; omega))
      · exact bot_le)
  have loss : (ker U (t i)).leak (D i) ≤ d := by
    rw [Sub.leak_eq]
    exact (sub_le_sub_right (Sub.dim_mono (sup_le
      (kp (j:=v) (by unfold i; standardize; omega)) inc)) _).trans y
  have a : f.image (D i) ⊆ₐ[g] (t i).image (D i) ⊔ U := by
    rw [Hom.image_leAt]
    refine (Sub.join_leAt_iff ..).mpr ?_
    intro j
    unfold piece
    split
    · rw [← Hom.image_leAt]
      exact (line i hi _ ‹_›).trans (.of_le
        (sup_le_sup_right ((t i).image_mono (kp (j:=j) ‹_›)) U))
    · exact .of_le bot_le
  exact ⟨i,hi,(against (low i) a).trans (by xrtrop -triggers only [loss])⟩

/-- Interpolation premise for scratch. -/
theorem interpolate (U : V.Sub) (f a b c d : V ⟶ₕ V)
    (e : f = a.comp c + d.comp b)
    (comm : b.comp c = c.comp b)
    (hc : c.image U ⊆ₐ[g] U)
    (hd : d.image U ⊆ₐ[g] U) :
    f.image (ker U b) ⊆ₐ[g] a.image (ker U b) ⊔ U := by
  rw [e]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  simp only [ker,Sub.mem_inf,Hom.mem_preimage] at hy
  refine Sub.mem_sup.mpr ⟨_,a.mem_image_of_mem (x:=c y) ?_,_,hd (d.mem_image_of_mem hy.2), by simp⟩
  rw [ker,Sub.mem_inf,Hom.mem_preimage]
  exact ⟨hc (c.mem_image_of_mem hy.1),by
    rw [← Hom.comp_apply,comm,Hom.comp_apply]
    exact hc (c.mem_image_of_mem hy.2)⟩

end Scratch

end OAI.NumberTheory.RankCircuits.VF.Forge
